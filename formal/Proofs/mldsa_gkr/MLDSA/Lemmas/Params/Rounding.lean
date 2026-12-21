module

public import MLDSA.Lemmas.Rounding
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.SplitIfs

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec

-- FIPS 204 Table 1, Algorithms 36.2 and 40.1.
theorem rounding_sizes (p : Params) (hp : p.Admissible) :
    (p.γ₂ = 95232 ∧ p.m = 44) ∨ (p.γ₂ = 261888 ∧ p.m = 16) := by
  rcases hp.1 with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- Algorithm 36.1–8. The lower endpoint occurs only in class zero. -/
def constraintsFor (p : Params) (r : Zq) (v : Int × Int) : Prop :=
  (r.val : Int) = (v.1 * (2 * (p.γ₂ : Int)) + v.2) % (q : Int) ∧
  0 ≤ v.1 ∧ v.1 < (p.m : Int) ∧
  -(p.γ₂ : Int) ≤ v.2 ∧ v.2 ≤ (p.γ₂ : Int) ∧
  (v.2 = -(p.γ₂ : Int) → v.1 = 0)

-- Algorithm 36.1–8.
theorem decompose_constraints (p : Params) (hp : p.Admissible) (r : Zq) :
    constraintsFor p r (p.Decompose r) := by
  let : NeZero q := ⟨by decide⟩
  have hx : (r.val : Int) < 8380417 := by
    have h := ZMod.val_lt r
    change r.val < 8380417 at h
    omega
  have hn : 0 ≤ (r.val : Int) := Int.natCast_nonneg _
  unfold constraintsFor Params.Decompose centeredMod
  generalize (r.val : Int) = x at *
  rcases rounding_sizes p hp with ⟨hg, hm⟩ | ⟨hg, hm⟩ <;>
    norm_num [q, hg, hm] <;> split_ifs <;> simp_all <;> lia

-- Algorithm 36.2–5, including every residue that takes the exceptional branch.
theorem decompose_exception (p : Params) (_hp : p.Admissible) (r : Zq)
    (ht : (r.val : Int) - centeredMod r.val (2*p.γ₂) = (q : Int) - 1) :
    p.Decompose r = (0, centeredMod r.val (2*p.γ₂) - 1) := by
  simp only [Params.Decompose, ht, ↓reduceIte]

-- Algorithm 36.2–5. At q - γ₂ the exceptional branch attains its minimum.
theorem decompose_tie (p : Params) (hp : p.Admissible) :
    let r : Zq := ↑(q - p.γ₂)
    (r.val : Int) - centeredMod r.val (2*p.γ₂) = (q : Int) - 1 ∧
    p.Decompose r = (0, -(p.γ₂ : Int)) := by
  rcases rounding_sizes p hp with ⟨hg, _⟩ | ⟨hg, _⟩ <;>
    dsimp only [Params.Decompose] <;> rw [hg] <;> exact ⟨rfl, rfl⟩

-- Algorithm 36.1–8. Only a single crossing of the modulus is possible.
theorem single_crossing (x : Int) (h : x % 8380417 = 0)
    (hl : -16760834 < x) (hu : x < 16760834) :
    x = -8380417 ∨ x = 0 ∨ x = 8380417 := by
  have he := Int.emod_add_mul_ediv x 8380417
  have : x / 8380417 = -1 ∨ x / 8380417 = 0 ∨ x / 8380417 = 1 := by omega
  omega

-- Algorithm 36.1–8.
theorem decompose_unique (p : Params) (hp : p.Admissible) (r : Zq) :
    ∃! v : Int × Int, constraintsFor p r v := by
  refine ⟨p.Decompose r, decompose_constraints p hp r, ?_⟩
  rintro ⟨a,b⟩ hv
  have hd := decompose_constraints p hp r
  rcases he : p.Decompose r with ⟨c,d⟩
  rw [he] at hd
  dsimp [constraintsFor] at hv hd
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hv.1.symm.trans hd.1)
  replace hv := hv.2
  replace hd := hd.2
  rcases rounding_sizes p hp with ⟨hg, hk⟩ | ⟨hg, hk⟩ <;>
    norm_num [q, hg, hk] at hv hd hm <;>
    have hc := single_crossing _ hm (by omega) (by omega) <;> clear hm <;>
    simp only [Prod.mk.injEq] <;> omega

/-- Algorithms 37.1–2 and 38.1–2 project the same pair. -/
def HighBits (p : Params) (r : Zq) := (p.Decompose r).1
def LowBits (p : Params) (r : Zq) := (p.Decompose r).2

/-- Algorithm 39.1–3. -/
def MakeHint (p : Params) (z r : Zq) : Bool :=
  decide (HighBits p r ≠ HighBits p (r + z))

-- Algorithms 36.1–8 and 40.1–5.
theorem useHint_unique (p : Params) (hp : p.Admissible) (r : Zq) (h : Bool) :
    ∃! v : Int × Int, constraintsFor p r v ∧
      p.UseHint h r = if h then
        if v.2 > 0 then (v.1 + 1) % (p.m : Int) else (v.1 - 1) % (p.m : Int)
      else v.1 := by
  refine ⟨p.Decompose r, ⟨decompose_constraints p hp r, ?_⟩, ?_⟩
  · cases h <;> rfl
  · exact fun _ hv => (decompose_unique p hp r).unique hv.1 (decompose_constraints p hp r)

-- Algorithm 40.3.
theorem wrap_up (p : Params) (_hp : p.Admissible) (r : Zq)
    (top : HighBits p r = (p.m : Int) - 1) (pos : 0 < LowBits p r) :
    p.UseHint true r = 0 := by
  change (if LowBits p r > 0 then (HighBits p r + 1) % (p.m : Int) else _) = _
  rw [ite_eq_left pos, top, sub_add_cancel, Int.emod_self]

-- Algorithm 40.4.
theorem wrap_down (p : Params) (hp : p.Admissible) (r : Zq)
    (zero : HighBits p r = 0) (nonpos : LowBits p r ≤ 0) :
    p.UseHint true r = (p.m : Int) - 1 := by
  change (if LowBits p r > 0 then _ else (HighBits p r - 1) % (p.m : Int)) = _
  rw [ite_eq_right (not_lt.mpr nonpos), zero]
  rcases rounding_sizes p hp with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;> decide

-- Algorithm 40.1–5.
theorem useHint_range (p : Params) (hp : p.Admissible) (h : Bool) (r : Zq) :
    0 ≤ p.UseHint h r ∧ p.UseHint h r < (p.m : Int) := by
  have hd := (decompose_constraints p hp r).2
  have hm : 0 < (p.m : Int) := by
    rcases rounding_sizes p hp with ⟨_, hm⟩ | ⟨_, hm⟩ <;> omega
  cases h
  · exact ⟨hd.1, hd.2.1⟩
  · simp only [Params.UseHint, ↓reduceIte]
    split <;> exact ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

-- Algorithm 40.3–4 in the two closed high-bit ranges.
theorem adjacent (p : Params) (hp : p.Admissible) (a : Int) (ha : 0 ≤ a)
    (hb : a < (p.m : Int)) :
    (a + 1) % (p.m : Int) = (if a + 1 = (p.m : Int) then 0 else a + 1) ∧
    (a - 1) % (p.m : Int) = (if a = 0 then (p.m : Int) - 1 else a - 1) := by
  constructor
  · split
    · rename_i h
      rw [h, Int.emod_self]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  · split
    · subst a
      rcases rounding_sizes p hp with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;> decide
    · exact Int.emod_eq_of_lt (by omega) (by omega)

-- Algorithms 36.1–8, 37.1–2, 39.1–3 and 40.1–5, coefficientwise (§7.4).
theorem useHint_makeHint (p : Params) (hp : p.Admissible) (z r : Zq)
    (hz : |centered z| ≤ (p.γ₂ : Int)) :
    p.UseHint (MakeHint p z r) r = HighBits p (r + z) := by
  let : NeZero q := ⟨by decide⟩
  have hc : ((centered z : Int) : Zq) = z := by
    unfold centered centeredMod
    dsimp only
    split <;> rw [show (z.val : Int) % (q : Int) = ↑z.val from
      Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (ZMod.val_lt z))] <;>
      simp [Int.cast_sub]
  have hs : ((r + z).val : Int) = ((r.val : Int) + centered z) % (q : Int) := by
    rw [← ZMod.val_intCast, Int.cast_add, hc, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hv := decompose_constraints p hp r
  have hw := decompose_constraints p hp (r + z)
  unfold Params.UseHint MakeHint HighBits
  rcases he : p.Decompose r with ⟨a,b⟩
  rcases hf : p.Decompose (r + z) with ⟨c,d⟩
  rw [he] at hv
  rw [hf] at hw
  rw [abs_le] at hz
  simp only [constraintsFor, decide_eq_true_eq] at hv hw ⊢
  rw [hv.1, Int.emod_add_emod, hw.1, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hs
  replace hv := hv.2
  replace hw := hw.2
  have ⟨up, down⟩ := adjacent p hp a hv.1 hv.2.1
  rw [up, down]
  rcases rounding_sizes p hp with ⟨hg, hm⟩ | ⟨hg, hm⟩ <;>
    norm_num [q, hg, hm] at hv hw hs hz ⊢ <;>
    have hx := single_crossing _ hs (by omega) (by omega) <;>
    clear hs <;> split_ifs <;> omega

-- Algorithm 40.1–5 and §2.3. Distance is measured modulo q.
theorem useHint_bound (p : Params) (hp : p.Admissible) (h : Bool) (r : Zq) :
    |centered (r - ((p.UseHint h r * (2 * (p.γ₂ : Int)) : Int) : Zq))| ≤
      2 * (p.γ₂ : Int) + 1 := by
  let : NeZero q := ⟨by decide⟩
  have sub (x : Int) : centered (r - (x : Zq)) = centeredMod ((r.val : Int) - x) q := by
    have he : r - (x : Zq) = (((r.val : Int) - x : Int) : Zq) := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he, centered, ZMod.val_intCast]
    simp only [centeredMod, Int.emod_emod]
  rw [sub, abs_le]
  have hv := decompose_constraints p hp r
  unfold Params.UseHint centeredMod
  rcases he : p.Decompose r with ⟨a,b⟩
  rw [he] at hv
  dsimp [constraintsFor] at hv
  simp only [hv.1, Int.emod_sub_emod]
  replace hv := hv.2
  have ⟨up, down⟩ := adjacent p hp a hv.1 hv.2.1
  simp only [up, down]
  rcases rounding_sizes p hp with ⟨hg, hm⟩ | ⟨hg, hm⟩ <;>
    norm_num [q, hg, hm] at hv ⊢ <;> split_ifs <;> omega

end MLDSA.Lemmas.Parametric
