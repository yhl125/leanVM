module

public import MLDSA.Lemmas.Params.Encoding
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.SplitIfs

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec
open MLDSA.Lemmas.ZEncoding (vector_fold_max_lt)

-- Algorithm 8.13 and §2.3, before reduction.
def integerInfinityNorm (p : Params) (z : IntPolyVec p.l) : Nat :=
  z.foldl (fun acc w => max acc (w.foldl (fun b x => max b x.natAbs) 0)) 0

theorem integer_norm_iff_coeff_bound (p : Params) (hp : p.Admissible) (z : IntPolyVec p.l) :
    integerInfinityNorm p z < p.γ₁ - p.β ↔
      ∀ i, i < p.l → ∀ j, j < n → |z[i]![j]!| ≤ ((p.γ₁ - p.β - 1 : Nat) : Int) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,_⟩ := hp
  have hpos : 0 < p.γ₁ - p.β := Nat.sub_pos_of_lt hb
  simp only [integerInfinityNorm, vector_fold_max_lt, hpos, true_and]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← Int.natCast_natAbs]
  omega

-- Algorithms 19.4 and 8.9,13. The full decoding interval lies inside the centred interval.
theorem centered_z (p : Params) (hp : p.Admissible) (x : Int)
    (hx : -((p.γ₁ - 1 : Nat) : Int) ≤ x ∧ x ≤ (p.γ₁ : Int)) :
    centered (x : Zq) = x := by
  let : NeZero q := ⟨by decide⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hq,_⟩ := hp
  unfold centered centeredMod
  rw [ZMod.val_intCast]
  norm_num [q] at hq ⊢
  split_ifs <;> omega

-- Algorithm 8.9,13 and §2.3.
theorem vectorInfinityNorm_toRq (p : Params) (hp : p.Admissible)
    (z : IntPolyVec p.l) (hz : InRange p z) :
    vectorInfinityNorm (z.map toRq) = integerInfinityNorm p z := by
  have he : (z.map toRq).map (fun a => infinityNorm a) =
      z.map (fun a => a.foldl (fun b x => max b x.natAbs) 0) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map]
    unfold infinityNorm toRq
    rw [Vector.foldl_map]
    have he' : (z[i].map (fun r : Int => (centered (r : Zq)).natAbs)) =
        z[i].map (fun r => r.natAbs) := by
      apply Vector.ext
      intro j hj
      simp only [Vector.getElem_map]
      rw [centered_z p hp _ (by simpa only [getElem!_pos, hi, hj] using hz i hi j hj)]
    simpa only [Vector.foldl_map] using congrArg (fun a : Vector Nat n => a.foldl max 0) he'
  simpa only [Vector.foldl_map, vectorInfinityNorm, integerInfinityNorm] using
    congrArg (fun a : Vector Nat p.l => a.foldl max 0) he

-- Algorithm 8.13, strict at γ₁ - β.
theorem residue_norm_iff_coeff_bound (p : Params) (hp : p.Admissible)
    (z : IntPolyVec p.l) (hz : InRange p z) :
    vectorInfinityNorm (z.map toRq) < p.γ₁ - p.β ↔
      ∀ i, i < p.l → ∀ j, j < n → |z[i]![j]!| ≤ ((p.γ₁ - p.β - 1 : Nat) : Int) := by
  rw [vectorInfinityNorm_toRq p hp z hz, integer_norm_iff_coeff_bound p hp]

end MLDSA.Lemmas.Parametric
