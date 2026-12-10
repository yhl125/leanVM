import MldsaGkr.Reduction.LinearConsistency.Pins

namespace MldsaGkr.Reduction.LinearConsistency
open MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction.TerminalDraw (Bits address)
open MldsaGkr.Reduction.Sumcheck
open Finset MvPolynomial
noncomputable section
open scoped Classical

abbrev drawDim (p : ℕ) := locationDim + p
variable {E : Type*} [Field E] {p : ℕ}

/-- PermutationHead and DigestLane have fresh location and position weights. The remaining
non-source claims use their own, already fixed points and enter as scalars. -/
structure Claims (E : Type*) (p : ℕ) where
  head : Fin (2^p) → Fin 1024 → E
  digest : Fin 4 → E
  scalar : ThetaTerm → E

def coordinates {d p : ℕ} (hd : d ≤ locationDim) : Fin (d+p) → Fin (drawDim p) :=
  Fin.append (fun i => (i.castLE hd).castAdd p) (fun i => i.natAdd locationDim)

def weighted {d : ℕ} (hd : d ≤ locationDim) (a : Fin (2^p) → Fin (2^d) → E) :=
  interpolate (coordinates hd) fun b =>
    a (address p (fun i => b (i.natAdd d))) (address d (fun j => b (j.castAdd p)))

def sampleVertex {d p : ℕ} (i : Fin (2^p)) (j : Fin (2^d)) : Bits (drawDim p) :=
  Fin.append (fun k => if h : k.val < d then (address d).symm j ⟨_,h⟩ else false)
    ((address p).symm i)

theorem weighted_at {d : ℕ} (hd : d ≤ locationDim) (a : Fin (2^p) → Fin (2^d) → E)
    (i : Fin (2^p)) (j : Fin (2^d)) :
    eval (vertex (sampleVertex i j)) (weighted hd a) = a i j := by
  unfold weighted
  rw [interpolate_at]
  simp [coordinates, sampleVertex, Fin.append_left, Fin.append_right]

/-- A false coefficient can be witnessed before sampling, including at a
Boolean vertex for a location-dependent claim. -/
def discrepancy (g : Stack (2^p)) (c v : Claims E p) (t : ThetaTerm) :
    MvPolynomial (Fin (drawDim p)) E :=
  match t with
  | .wiring s => match slot s with
    | .pins f => weighted (local_le f) (fun i j => residual g i f j)
    | .reserved => 0
    | .permutationHead => weighted (d := 10) (by decide) (fun i j =>
        if j.val / 32 < 22 ∧ j.val % 32 < 25 then c.head i j - v.head i j else 0)
    | .digestLane => weighted (d := 2) (by decide) (fun i j => if i.val = 0 then c.digest j - v.digest j else 0)
  | t => C (c.scalar t - v.scalar t)

private theorem weighted_degree {d : ℕ} (hd : d ≤ locationDim)
    (a : Fin (2^p) → Fin (2^d) → E) : (weighted hd a).totalDegree ≤ drawDim p :=
  (degree_interpolate ..).trans (Nat.add_le_add_right hd p)

private theorem discrepancy_degree (g : Stack (2^p)) (c v : Claims E p) (t : ThetaTerm) :
    (discrepancy g c v t).totalDegree ≤ drawDim p := by
  cases t with
  | wiring s =>
    simp only [discrepancy]
    cases slot s <;> first | exact weighted_degree .. | simp
  | _ => simp only [discrepancy, totalDegree_C, Nat.zero_le]

def batchError (g : Stack (2^p)) (c v : Claims E p) (x : Fin (drawDim p) → E) (θ : E) :=
  (powers (m := batchDegree) (fun j => eval x (discrepancy g c v (termAt j)))).eval θ

/-- Incoming failures before the fresh challenges. Reserved slots carry no claim;
PermutationHead has 22 heads of 25 lanes and DigestLane has four words at position zero. -/
def FalseTerm (g : Stack (2^p)) (c v : Claims E p) : ThetaTerm → Prop
  | .wiring s => match slot s with
    | .pins f => ∃ i, ¬ Equations g i f
    | .reserved => False
    | .permutationHead => ∃ i j, j.val / 32 < 22 ∧ j.val % 32 < 25 ∧ c.head i j ≠ v.head i j
    | .digestLane => ∃ j, c.digest j ≠ v.digest j
  | t => c.scalar t ≠ v.scalar t

private theorem false_polynomial [CharP E 2] (g : Stack (2^p)) (c v : Claims E p)
    (t : ThetaTerm) (bad : FalseTerm g c v t) : discrepancy g c v t ≠ 0 := by
  intro hz
  cases t with
  | wiring s =>
    have atVertex {d : ℕ} {hd : d ≤ locationDim} {a : Fin (2^p) → Fin (2^d) → E}
        (zero : weighted hd a = 0) (i j) : a i j = 0 := by
      rw [← weighted_at hd a i j, zero, map_zero]
    simp only [FalseTerm, discrepancy] at bad hz
    cases hs : slot s <;> simp only [hs] at bad hz
    case pins f =>
      obtain ⟨i,fail⟩ := bad
      exact fail ((family_linear_iff g i f).mp (atVertex hz i))
    case permutationHead =>
      obtain ⟨i,j,hh,hl,fail⟩ := bad
      exact fail (sub_eq_zero.mp (by simpa [hh,hl] using atVertex hz i j))
    case digestLane =>
      obtain ⟨j,fail⟩ := bad
      exact fail (sub_eq_zero.mp (by simpa using atVertex hz ⟨0,by positivity⟩ j))
  | _ =>
    apply bad
    exact sub_eq_zero.mp (C_eq_zero.mp hz)

/-- A false incoming claim makes the native θ coefficient nonzero. Counting
joint agreement points charges at most the location/position dimension plus
the highest exponent, even when other terms are simultaneously false. -/
theorem joint_residual_bad_le [CharP E 2] [Fintype E] [DecidableEq E] (g : Stack (2^p))
    (c v : Claims E p) (bad : ∃ t, FalseTerm g c v t) :
    (univ.filter (fun z : (Fin (drawDim p) → E) × E => batchError g c v z.1 z.2 = 0)).card ≤
      (drawDim p + batchDegree) * Fintype.card E ^ drawDim p := by
  obtain ⟨t,ht⟩ := bad
  apply joint_coeff_bad_le
  refine ⟨t.exponent, ?_, discrepancy_degree ..⟩
  simpa only [termAt_exponent] using false_polynomial g c v t ht

end
end MldsaGkr.Reduction.LinearConsistency
