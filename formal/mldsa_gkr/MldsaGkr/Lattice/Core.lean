module

public import MldsaGkr.Lattice.Forward
public import MldsaGkr.Lattice.Inverse
public import MLDSA.Spec.Verify

@[expose] public section
namespace MldsaGkr.Lattice
open MLDSA.Spec Finset

def zMember (j : Fin 4) : Fin 13 := ⟨j.val, by lia⟩
def wMember (r : Fin 4) : Fin 13 := ⟨4 + r.val, by lia⟩
def tMember (r : Fin 4) : Fin 13 := ⟨8 + r.val, by lia⟩
def rowAddr (r : Fin 4) (f : Fin 256) : Fin 1024 := ⟨f.val + 256 * r.val, by lia⟩
def matrixAddr (r j : Fin 4) (f : Fin 256) : Fin 4096 :=
  ⟨f.val + 256 * (4 * r.val + j.val), by lia⟩

def inputPoly (W : Trace) : Rq := Vector.ofFn fun t => (W 0 t : Zq)

def samples (ρ : Bytes) (r j : Fin 4) : Rq :=
  RejNTTPoly (ρ ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1)

/-- ML-DSA specification verifyInternal, line 9, after pkDecode and sigDecode supply the inputs. -/
def wApprox (ρ ctilde : Bytes) (z : IntPolyVec l) (t1 : IntPolyVec k) : PolyVec k :=
  (matVec (ExpandA ρ) (z.map toRq)).zipWith
    (fun az_i t => rqSub az_i (rqMul (toRq (SampleInBall ctilde)) (scaleT1 t))) t1

-- Check the named expression against the local let that actually feeds ML-DSA specification's UseHint.
example (pk : PublicKey) (msg : Message) (sig : Signature)
    (ρ ctilde : Bytes) (z : IntPolyVec l) (t1 : IntPolyVec k) (h : Hint)
    (hp : pkDecode pk = some (ρ, t1)) (hs : sigDecode sig = some (ctilde, z, h)) :
    verifyInternal pk msg sig =
      (let mu := SHAKE256Bits (BytesToBits (SHAKE256 pk 64) ++ msg) 64
       let w1 := h.zipWith (fun hi wi => hi.zipWith UseHint wi) (wApprox ρ ctilde z t1)
       vectorInfinityNorm (z.map toRq) < γ₁ - β && ctilde == SHAKE256 (mu ++ w1Encode w1) (lambda/4)) := by
  simp only [verifyInternal, hp, hs, wApprox]
  rfl

/-- TransformOutput substitutes the stage-eight members directly into each integer row. -/
def Pointwise (W : Fin 13 → Trace) (AcceptedOutput : Fin 4096 → ℤ) (K : Fin 1024 → ℤ) : Prop :=
  ∀ r f, (∑ j : Fin 4, AcceptedOutput (matrixAddr r j f) * W (zMember j) 8 f) -
    W 12 8 f * W (tMember r) 8 f - W (wMember r) 8 f - (K (rowAddr r f) - q) * q = 0

private theorem eval_add (a b : Rq) (f : Fin 256) :
    (ev (rqAdd a b)).get f = (ev a).get f + (ev b).get f := by
  have at_i (i : Fin 256) : (rqAdd a b).get i = a.get i + b.get i :=
    Vector.getElem_zipWith (f := (· + ·)) i.isLt
  simp only [ev_get, evalAt, at_i, add_mul, sum_add_distrib]

private theorem eval_sub (a b : Rq) (f : Fin 256) :
    (ev (rqSub a b)).get f = (ev a).get f - (ev b).get f := by
  have at_i (i : Fin 256) : (rqSub a b).get i = a.get i - b.get i :=
    Vector.getElem_zipWith (f := (· - ·)) i.isLt
  simp only [ev_get, evalAt, at_i, sub_mul, sum_sub_distrib]

private theorem eval_matVec (A : Matrix) (Z : PolyVec l) (r : Fin 4) (f : Fin 256) :
    (ev ((matVec A Z).get r)).get f =
      ∑ j : Fin 4, (ev ((A.get r).get j)).get f * (ev (Z.get j)).get f := by
  let step (row : Vector Rq l) (p : Rq) (j : Nat) := rqAdd p (rqMul row[j]! Z[j]!)
  let g (j : Nat) := (ev ((A.get r)[j]!)).get f * (ev (Z[j]!)).get f
  have fold (js : List Nat) (p : Rq) :
      (ev (js.foldl (step (A.get r)) p)).get f =
        js.foldl (fun v j => v + g j) ((ev p).get f) := by
    induction js generalizing p with
    | nil => rfl
    | cons j js ih => simp only [List.foldl_cons, ih, step, eval_add, ev_mul, g]
  have row : (matVec A Z).get r =
      (List.range l).foldl (step (A.get r)) (Vector.replicate n 0) :=
    Vector.getElem_map (f := fun row => (List.range l).foldl (step row) (Vector.replicate n 0)) r.isLt
  have zero (i : Fin 256) : (Vector.replicate n (0 : Zq)).get i = 0 :=
    Vector.getElem_replicate i.isLt
  have initial : (ev (Vector.replicate n 0)).get f = 0 := by
    simp only [ev_get, evalAt, zero, zero_mul, sum_const_zero]
  rw [row, fold, initial, fold_sum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·)
    (congrArg (fun p : Rq => (ev p).get f) (getElem!_pos (A.get r) j.val j.isLt))
    (congrArg (fun p : Rq => (ev p).get f) (getElem!_pos Z j.val j.isLt))

private theorem approx_frequency (ρ ctilde : Bytes) (z : IntPolyVec l) (t1 : IntPolyVec k)
    (r : Fin 4) (f : Fin 256) :
    (ev ((wApprox ρ ctilde z t1).get r)).get f =
      (∑ j : Fin 4, (samples ρ r j).get f * (ev (toRq (z.get j))).get f) -
      (ev (toRq (SampleInBall ctilde))).get f * (ev (scaleT1 (t1.get r))).get f := by
  have wr : (wApprox ρ ctilde z t1).get r = rqSub ((matVec (ExpandA ρ) (z.map toRq)).get r)
      (rqMul (toRq (SampleInBall ctilde)) (scaleT1 (t1.get r))) :=
    Vector.getElem_zipWith (f := fun a t => rqSub a (rqMul (toRq (SampleInBall ctilde)) (scaleT1 t))) r.isLt
  have zget (j : Fin 4) : (z.map toRq).get j = toRq (z.get j) := Vector.getElem_map toRq j.isLt
  have cell (j : Fin 4) : ((ExpandA ρ).get r).get j = coefficientsFromSamples (samples ρ r j) := by
    change ((ExpandA ρ)[r.val])[j.val] = _
    simp only [ExpandA, Vector.getElem_ofFn, samples]
  rw [wr, eval_sub, ev_mul, eval_matVec]
  simp only [zget, cell, fun p => (ev_inverse p).1]

private theorem input_get (W : Trace) (t : Fin 256) : (inputPoly W).get t = (W 0 t : Zq) :=
  Vector.getElem_ofFn (f := fun t => (W 0 t : Zq)) t.isLt

/-- The RoundingCoefficients rounding coefficients at one position equal ML-DSA specification line 9 modulo q. -/
theorem lattice_core (W : Fin 13 → Trace) (k' ep em : Fin 13 → Aux)
    (AcceptedOutput : Fin 4096 → ℤ) (K rd : Fin 1024 → ℤ)
    (ρ ctilde : Bytes) (z : IntPolyVec l) (t1 : IntPolyVec k)
    (bf : ∀ p, Residuals (W p) (k' p) (ep p) (em p)) (pw : Pointwise W AcceptedOutput K)
    (responseResidue : ∀ j, inputPoly (W (zMember j)) = toRq (z.get j))
    (roundingCoefficients : ∀ r t, W (wMember r) 0 t = rd (rowAddr r t))
    (scaledKey : ∀ r, inputPoly (W (tMember r)) = scaleT1 (t1.get r))
    (challengePolynomial : inputPoly (W 12) = toRq (SampleInBall ctilde))
    (ah : ∀ r j f, (AcceptedOutput (matrixAddr r j f) : Zq) = (samples ρ r j).get f)
    (r : Fin 4) (t : Fin 256) : (rd (rowAddr r t) : Zq) = ((wApprox ρ ctilde z t1).get r).get t := by
  have output (p : Fin 13) (f : Fin 256) : (W p 8 f : Zq) = (ev (inputPoly (W p))).get f := by
    rw [forward_network _ _ _ _ (bf p), ev_get]
    exact congrArg (fun g => evalAt g f) (funext fun i => (input_get _ i).symm)
  have freqs : ev (inputPoly (W (wMember r))) = ev ((wApprox ρ ctilde z t1).get r) := by
    apply Vector.ext
    intro i hi
    let f : Fin 256 := ⟨i, hi⟩
    change (ev (inputPoly (W (wMember r)))).get f = (ev ((wApprox ρ ctilde z t1).get r)).get f
    rw [approx_frequency]
    have eq := congrArg (fun x : ℤ => (x : Zq)) (pw r f)
    push_cast at eq
    simp only [ZMod.natCast_self, mul_zero, sub_zero, output, responseResidue, scaledKey, challengePolynomial, ah] at eq
    exact (sub_eq_zero.mp eq).symm
  have coeffs := congrArg coefficientsFromSamples freqs
  simp only [fun p => (ev_inverse p).2] at coeffs
  rw [← roundingCoefficients, ← input_get]
  exact congrArg (fun p : Rq => p.get t) coeffs

end MldsaGkr.Lattice
