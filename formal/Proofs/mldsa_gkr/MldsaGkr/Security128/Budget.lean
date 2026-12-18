import MldsaGkr.Security128.Inner

namespace MldsaGkr.Security128
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open MldsaGkr.Verifier
open scoped ENNReal

theorem front_price {p b m : ℕ} {key : String} (lo : 4 ≤ p) (hi : p ≤ 24)
    (h : (key,b,m) ∈ frontBudget) {x} (hx : x ∈ uses p) (name : x.1 = key) :
    rawError x.2.1 ≤ (2 : ℝ≥0∞)⁻¹^b := by
  rw [rawError, Whir.Params.div_card]
  exact Whir.Params.natMul_inv_pow_le
    ((front_use lo hi h).2.1 x (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr name⟩))

/-- Identify the group or WHIR row which bounds the actual conditional escape.
    In the first case the parts belong to one price, even for adjacent draws. -/
theorem classified {n} (tag : validCount n) {d h q}
    (reach : (program n (generated (depth n)) d).Reachable h) (boundary : Boundary h)
    (after : (program n (generated (depth n)) d).after h = some q) (start : StartsGroup q) :
    let s := generated (depth n)
    ∃ r : Price, 0 < r.repetitions ∧ r.work = grindBits h ∧
      (cert n s d).ε h ≤ rawError r.numerator ∧
      ((cert n s d).D h → esc (cert n s d).D h q ≤ rawError r.numerator) ∧
      ((∃ g ∈ groups (depth n), g.row = triple r) ∨ r ∈ ringPrices (depth n) s.ℓ₀ s.ℓ₀ ∨
        r ∈ levelPrices s.levels) := by
  obtain ⟨r,mem,pos,work,cost,escape⟩ := per_prefix tag reach boundary after start
  refine ⟨r,pos,work,cost,escape,?_⟩
  simp only [prices,List.mem_append] at mem
  rcases mem with (hf|hr)|hw
  · left
    apply List.mem_map.mp
    rw [(front128 (depth_ge n) (by have := tag.2; omega)).1]
    exact List.mem_map_of_mem hf
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hw)

/-- The number of preceding levels selects the applicable per-round cap. -/
theorem level_use {p} (lo : 4 ≤ p) (hi : p ≤ 24) {pre rest : List Level} {lv : Level}
    (atLevel : (generated p).levels = pre ++ lv :: rest) :
    let (k,r,f,a,t,_) := lv
    let next := (rest.head?.map listAt).getD 0
    let b := if pre.isEmpty then 56 else 55
    f = (if pre.isEmpty then 6 else 4) ∧ foldPrice lv ≤ 2^b ∧
      charge 17 (queryPrice (2^(k+r)) a t next) ≤ 2^(if p ≤ 14 then 64 else b) ∧
      pairs next * k ≤ 2^29 ∧ (rest.isEmpty = true → k ≤ 5) := by
  have ok := (plain128 lo hi).2.2.2.2.1
  rw [atLevel] at ok
  have tail (xs : List Level) (first : Bool) (h : levelsOK p first (xs ++ lv :: rest) = true) :
      levelsOK p (xs.isEmpty && first) (lv :: rest) = true := by
    induction xs generalizing first with
    | nil => simpa using h
    | cons v xs ih =>
      simp only [List.cons_append, levelsOK, Bool.and_eq_true] at h
      simpa using ih false h.2
  have hv := tail pre true ok
  rw [Bool.and_true, levelsOK] at hv
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1

theorem margin_iff (N g : ℕ) : N * 2^128 ≤ 2^(192+g) ↔ N ≤ 2^(64+g) := by
  rw [show 192+g = 64+g+128 by omega, pow_add (2 : ℕ) (64+g) 128]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide : 0 < 2)),
    fun h => Nat.mul_le_mul_right _ h⟩

theorem margin128 {n : ℕ} (tag : validCount n) (d : Digest256) (h : List Ev) :
    let p := depth n
    let s := generated p
    Checked p s ∧ transcriptSum s s.ℓ₀ = (record p).2.1 ∧
    2⁻¹ ^ min (grindBits h) 64 * (cert n s d).ε h ≤ min (2⁻¹^128) (price (subtotal p)) := by
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; omega
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  have a := group_discount n tag.1 (header_of_tag tag.2) _ hs d h
  have sharp := sharp_margin_every_n n tag.1
  simp only [scheduleFor,tagBound,ite_eq_left tag.2] at sharp
  exact ⟨hs,(Census.transcript_sum lo hs _).trans (accounts lo hi).2.2.2.1,
    le_min (a.trans sharp) (a.trans (paid lo hi))⟩

/-- Witnesses against carrying the private table caps into the stock range.
    The levelPrices query is at row 1 of each three-row block. -/
def queryUnits (p i : ℕ) : ℕ :=
  let r := (levelPrices (generated p).levels)[3*i+1]?.getD ⟨0,0,0⟩
  charge r.work r.numerator

theorem replacements :
    queryUnits 5 0 = 13756098433873577733 ∧ queryUnits 14 1 = 10504525224530822132 ∧
    2^63 < queryUnits 5 0 ∧ 2^63 < queryUnits 14 1 := by decide +kernel

end MldsaGkr.Security128
