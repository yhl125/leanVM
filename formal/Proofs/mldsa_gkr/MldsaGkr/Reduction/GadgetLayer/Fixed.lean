import MldsaGkr.Reduction.GadgetLayer.Wiring

namespace MldsaGkr.Reduction.GadgetLayer
open Finset Polynomial TerminalDraw FixedProjection
noncomputable section
variable {E : Type*} [Field E] [CharP E 2]
variable {k width live : ℕ}
abbrev Local (live : ℕ) := Fin (Nat.clog 2 live)
abbrev Terms (live : ℕ) := Position live × Bool

def kappa (s : E) := ∑ i : Lane, laneWeight s i

def packRows (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (b : Bits k) (j : Terms live) : PairRow E :=
  let g := gateAt L j.1
  let form := fun ts => packedForm ts B s (address k b)
  if j.2 then ⟨form g.x, form g.y⟩ else ⟨kappa s, form g.z⟩

def packWeights (a : Fin live → E) (j : Terms live) := weightAt a j.1

def localRows (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) (b : Bits (Nat.clog 2 live)) : PositionRow E :=
  let g := gateAt L (address _ b)
  let form := fun ts => ∑ t, incidence ts t * column B (laneWeight s) r t
  ⟨weightAt a (address _ b), form g.z, form g.x, form g.y⟩

theorem pack_start (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) (ms : Fin k → Normal E) :
    truth (products (packWeights a)) (normCoords r ms) (packRows L B s) =
      (honest L B r a).eval s := by
  rw [honest_eval, ← (address k).sum_comp]
  simp only [truth, weighted, Function.comp_apply, products, Fintype.sum_prod_type,
    Fintype.sum_bool, packRows, packWeights, Bool.false_eq_true, ite_false, ite_true,
    normCoords, Normal.coord, pack_eq_weight, weight, packedForm, kappa, mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  ring

theorem pack_finish (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) (ms : Local live → Cubic E) :
    products (packWeights a) (folded bindPairs r (packRows L B s)) =
      truth (gateValue (kappa s)) (fun i => (ms i).coord) (localRows L B s r a) := by
  have constant : (∑ b, weight r b * kappa s) = kappa s := by
    rw [← sum_mul]
    unfold weight
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then r i else 1-r i)]
    simp
  let v := packRows L B s
  have A (j : Terms live) := folded_linear bindPairs (fun t => (t j).a) (fun _ _ _ => rfl) r v
  have D (j : Terms live) := folded_linear bindPairs (fun t => (t j).b) (fun _ _ _ => rfl) r v
  unfold products
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [truth, weighted, Cubic.coord, prod_const_one, one_mul, Function.comp_apply]
  rw [← (address (Nat.clog 2 live)).sum_comp]
  apply sum_congr rfl
  intro b _
  change _ * (folded bindPairs r v (_,true)).a * _ + _ = _
  simp only [A, D, v, packRows, ite_true, Bool.false_eq_true, ite_false, constant,
    folded_form, localRows, gateValue, packWeights]
  ring

def localWeight (a : Fin live → E) (u : Local live → E) :=
  ∑ b, weight u b * weightAt a (address _ b)

omit [CharP E 2] in
theorem pos_finish (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) (u : Local live → E) :
    gateValue (kappa s) (folded PositionRow.bind u (localRows L B s r a)) =
      localWeight a u * (kappa s * actual L B s r u 0 +
        actual L B s r u 1 * actual L B s r u 2) := by
  unfold gateValue
  rw [folded_linear PositionRow.bind PositionRow.w (fun _ _ _ => rfl),
    folded_linear PositionRow.bind PositionRow.z (fun _ _ _ => rfl),
    folded_linear PositionRow.bind PositionRow.x (fun _ _ _ => rfl),
    folded_linear PositionRow.bind PositionRow.y (fun _ _ _ => rfl)]
  rfl

end
end MldsaGkr.Reduction.GadgetLayer
