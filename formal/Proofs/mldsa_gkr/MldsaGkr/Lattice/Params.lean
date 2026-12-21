module

public import MldsaGkr.Lattice.Core

@[expose] public section
namespace MldsaGkr.Lattice.Parametric
open MLDSA.Spec Finset

abbrev Member (p : Params) := Fin (p.l + 2*p.k + 1)
abbrev Rows (p : Params) := Fin (256*p.k)
abbrev Cells (p : Params) := Fin (256*(p.k*p.l))

def z (p : Params) (j : Fin p.l) : Member p := ⟨j.val, by omega⟩
def w (p : Params) (r : Fin p.k) : Member p := ⟨p.l + r.val, by omega⟩
def t (p : Params) (r : Fin p.k) : Member p := ⟨p.l + p.k + r.val, by omega⟩
def c (p : Params) : Member p := Fin.last _
def row (p : Params) (r : Fin p.k) (f : Fin 256) : Rows p := ⟨f.val + 256*r.val, by omega⟩
def cell (p : Params) (r : Fin p.k) (j : Fin p.l) (f : Fin 256) : Cells p :=
  ⟨f.val + 256*(p.l*r.val + j.val), by
    have h := Nat.mul_le_mul_left p.l r.isLt
    rw [Nat.mul_succ, Nat.mul_comm p.l p.k] at h
    omega⟩

def Pointwise (p : Params) (W : Member p → Trace) (A : Cells p → ℤ) (K : Rows p → ℤ) : Prop :=
  ∀ r f, (∑ j, A (cell p r j f) * W (z p j) 8 f) -
    W (c p) 8 f * W (t p r) 8 f - W (w p r) 8 f - (K (row p r f) - q) * q = 0

theorem pointwise44 : Pointwise p44 = Lattice.Pointwise := rfl

def samples (p : Params) (ρ : Bytes) (r : Fin p.k) (j : Fin p.l) : Rq :=
  RejNTTPoly (ρ ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1)

def wApprox (p : Params) (ρ ctilde : Bytes) (z : IntPolyVec p.l) (t1 : IntPolyVec p.k) : PolyVec p.k :=
  (p.matVec (p.ExpandA ρ) (z.map toRq)).zipWith
    (fun az_i t => rqSub az_i (rqMul (toRq (p.SampleInBall ctilde)) (scaleT1 t))) t1

theorem wApprox44 : wApprox p44 = Lattice.wApprox := rfl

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

theorem eval_matVec (p : Params) (A : p.Matrix) (Z : PolyVec p.l) (r : Fin p.k) (f : Fin 256) :
    (ev ((p.matVec A Z).get r)).get f =
      ∑ j : Fin p.l, (ev ((A.get r).get j)).get f * (ev (Z.get j)).get f := by
  let step (row : Vector Rq p.l) (p : Rq) (j : Nat) := rqAdd p (rqMul row[j]! Z[j]!)
  let g (j : Nat) := (ev ((A.get r)[j]!)).get f * (ev (Z[j]!)).get f
  have fold (js : List Nat) (p : Rq) :
      (ev (js.foldl (step (A.get r)) p)).get f =
        js.foldl (fun v j => v + g j) ((ev p).get f) := by
    induction js generalizing p with
    | nil => rfl
    | cons j js ih => simp only [List.foldl_cons, ih, step, eval_add, ev_mul, g]
  have row : (p.matVec A Z).get r =
      (List.range p.l).foldl (step (A.get r)) (Vector.replicate n 0) :=
    Vector.getElem_map (f := fun row => (List.range p.l).foldl (step row) (Vector.replicate n 0)) r.isLt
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

theorem approx_frequency (p : Params) (ρ ctilde : Bytes) (z : IntPolyVec p.l) (t1 : IntPolyVec p.k)
    (r : Fin p.k) (f : Fin 256) :
    (ev ((wApprox p ρ ctilde z t1).get r)).get f =
      (∑ j : Fin p.l, (samples p ρ r j).get f * (ev (toRq (z.get j))).get f) -
      (ev (toRq (p.SampleInBall ctilde))).get f * (ev (scaleT1 (t1.get r))).get f := by
  have wr : (wApprox p ρ ctilde z t1).get r = rqSub ((p.matVec (p.ExpandA ρ) (z.map toRq)).get r)
      (rqMul (toRq (p.SampleInBall ctilde)) (scaleT1 (t1.get r))) :=
    Vector.getElem_zipWith (f := fun a t => rqSub a (rqMul (toRq (p.SampleInBall ctilde)) (scaleT1 t))) r.isLt
  have zget (j : Fin p.l) : (z.map toRq).get j = toRq (z.get j) := Vector.getElem_map toRq j.isLt
  have cell (j : Fin p.l) : ((p.ExpandA ρ).get r).get j = coefficientsFromSamples (samples p ρ r j) := by
    change ((p.ExpandA ρ)[r.val])[j.val] = _
    simp only [Params.ExpandA, Vector.getElem_ofFn, samples]
  rw [wr, eval_sub, ev_mul, eval_matVec]
  simp only [zget, cell, fun p => (ev_inverse p).1]

private theorem input_get (W : Trace) (t : Fin 256) : (inputPoly W).get t = (W 0 t : Zq) :=
  Vector.getElem_ofFn (f := fun t => (W 0 t : Zq)) t.isLt

/-- The rounding coefficients at one position equal ML-DSA specification line 9 modulo q. -/
theorem lattice_core (P : Params) (W : Member P → Trace) (k' ep em : Member P → Aux)
    (AcceptedOutput : Cells P → ℤ) (K rd : Rows P → ℤ)
    (ρ ctilde : Bytes) (z : IntPolyVec P.l) (t1 : IntPolyVec P.k)
    (bf : ∀ p, Residuals (W p) (k' p) (ep p) (em p)) (pw : Pointwise P W AcceptedOutput K)
    (responseResidue : ∀ j, inputPoly (W (Parametric.z P j)) = toRq (z.get j))
    (roundingCoefficients : ∀ r t, W (w P r) 0 t = rd (row P r t))
    (scaledKey : ∀ r, inputPoly (W (Parametric.t P r)) = scaleT1 (t1.get r))
    (challengePolynomial : inputPoly (W (c P)) = toRq (P.SampleInBall ctilde))
    (ah : ∀ r j f, (AcceptedOutput (cell P r j f) : Zq) = (samples P ρ r j).get f)
    (r : Fin P.k) (t : Fin 256) : (rd (row P r t) : Zq) = ((wApprox P ρ ctilde z t1).get r).get t := by
  have output (p : Member P) (f : Fin 256) : (W p 8 f : Zq) = (ev (inputPoly (W p))).get f := by
    rw [forward_network _ _ _ _ (bf p), ev_get]
    exact congrArg (fun g => evalAt g f) (funext fun i => (input_get _ i).symm)
  have freqs : ev (inputPoly (W (w P r))) = ev ((wApprox P ρ ctilde z t1).get r) := by
    apply Vector.ext
    intro i hi
    let f : Fin 256 := ⟨i, hi⟩
    change (ev (inputPoly (W (w P r)))).get f = (ev ((wApprox P ρ ctilde z t1).get r)).get f
    rw [approx_frequency]
    have eq := congrArg (fun x : ℤ => (x : Zq)) (pw r f)
    push_cast at eq
    simp only [ZMod.natCast_self, mul_zero, sub_zero, output, responseResidue, scaledKey, challengePolynomial, ah] at eq
    exact (sub_eq_zero.mp eq).symm
  have coeffs := congrArg coefficientsFromSamples freqs
  simp only [fun p => (ev_inverse p).2] at coeffs
  rw [← roundingCoefficients, ← input_get]
  exact congrArg (fun p : Rq => p.get t) coeffs

theorem lattice65 : type_of% (lattice_core p65) := lattice_core p65
theorem lattice87 : type_of% (lattice_core p87) := lattice_core p87

end MldsaGkr.Lattice.Parametric
