module

public import MLDSA.Lemmas.ZEncoding.Decode

@[expose] public section
namespace MLDSA.Lemmas.ZEncoding
open MLDSA.Spec

/-- Infinity norm of the integer coefficient vector before reduction modulo q. -/
def integerInfinityNorm (z : IntPolyVec l) : Nat :=
  z.foldl (fun acc p => max acc (p.foldl (fun b x => max b x.natAbs) 0)) 0

theorem list_fold_max_lt {α : Type} (xs : List α) (f : α → Nat) (a b : Nat) :
    xs.foldl (fun acc x => max acc (f x)) a < b ↔
      a < b ∧ ∀ x ∈ xs, f x < b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, max_lt_iff, and_assoc]

theorem vector_fold_max_lt {α : Type} [Inhabited α] {s : Nat} (xs : Vector α s)
    (f : α → Nat) (a b : Nat) :
    xs.foldl (fun acc x => max acc (f x)) a < b ↔
      a < b ∧ ∀ i, i < s → f xs[i]! < b := by
  rw [← Vector.foldl_toList, list_fold_max_lt]
  simp only [Vector.mem_toList_iff]
  rw [Vector.forall_mem_iff_forall_getElem]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun i hi => by simpa only [getElem!_pos xs i hi] using h i hi⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun i hi => by simpa only [getElem!_pos xs i hi] using h i hi⟩

/-- integer_norm_iff_coeff_bound: strict integer infinity norm is exactly the inclusive coefficient bound.
    This holds for all integer vectors, hence in particular for decoded z. -/
theorem integer_norm_iff_coeff_bound (z : IntPolyVec l) :
    integerInfinityNorm z < γ₁-β ↔
      ∀ i, i < l → ∀ j, j < n → |z[i]![j]!| ≤ ((γ₁-β-1 : Nat) : Int) := by
  simp only [integerInfinityNorm, vector_fold_max_lt]
  have hpos : 0 < γ₁-β := by decide
  simp only [hpos, true_and]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  norm_num [γ₁, β]
  rw [← Int.natCast_natAbs]
  lia

/-- On the whole z decoding interval, modular reduction and centred lifting are inverse. -/
theorem centered_z (x : Int) (hx : -((γ₁-1 : Nat) : Int) ≤ x ∧ x ≤ (γ₁ : Int)) :
    centered (x : Zq) = x := by
  let : NeZero q := ⟨by decide⟩
  have hv := ZMod.val_intCast (n := q) x
  unfold centered centeredMod
  rw [hv]
  norm_num [q, γ₁] at hx ⊢
  split_ifs <;> lia

theorem vectorInfinityNorm_toRq (z : IntPolyVec l) (hz : InRange z) :
    vectorInfinityNorm (z.map toRq) = integerInfinityNorm z := by
  have he : (z.map toRq).map (fun p => infinityNorm p) =
      z.map (fun p => p.foldl (fun b x => max b x.natAbs) 0) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map]
    unfold infinityNorm toRq
    rw [Vector.foldl_map]
    have hp : (z[i].map (fun r : Int => (centered (r : Zq)).natAbs)) =
        z[i].map (fun r => r.natAbs) := by
      apply Vector.ext
      intro j hj
      simp only [Vector.getElem_map]
      rw [centered_z _ (by simpa only [getElem!_pos, hi, hj] using hz i hi j hj)]
    have hf := congrArg (fun p : Vector Nat n => p.foldl max 0) hp
    simpa only [Vector.foldl_map] using hf
  have hf := congrArg (fun p : Vector Nat l => p.foldl max 0) he
  simpa only [Vector.foldl_map, vectorInfinityNorm, integerInfinityNorm] using hf

/-- residue_norm_iff_coeff_bound: the spec's centred Z_q norm has the same exact integer coefficient bound. -/
theorem residue_norm_iff_coeff_bound (z : IntPolyVec l) (hz : InRange z) :
    vectorInfinityNorm (z.map toRq) < γ₁-β ↔
      ∀ i, i < l → ∀ j, j < n → |z[i]![j]!| ≤ ((γ₁-β-1 : Nat) : Int) := by
  rw [vectorInfinityNorm_toRq z hz, integer_norm_iff_coeff_bound]

end MLDSA.Lemmas.ZEncoding
