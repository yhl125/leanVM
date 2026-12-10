import MldsaGkr.Profile
import MldsaGkr.Ledger.Shape
import LeanVM.Protocol.EndToEnd.Sound.Moves
import LeanVM.Protocol.EndToEnd.Sound.Assemble

/-!
This module establishes `sharp_margin_every_n` for the batch verifier.
-/

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Ledger
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal
set_option maxRecDepth 4096

structure Price where
  numerator : Nat
  work : Nat
  repetitions : Nat

def Price.margin (r : Price) := r.numerator ≤ 2^(min r.work 64 + 3)

def adaptive (m : String × Nat × Nat) : Price := ⟨m.2.1, grindingBits m.2.1, m.2.2⟩

def frontPrices (p : Nat) : List Price :=
  ((frontMoves p) ++ [Family.eightButterflies, .fourButterflies, .oneButterfly, .pw].flatMap (familyMoves p)).map adaptive

def ringPrices (p l b : Nat) : List Price :=
  [⟨max (pairs l * (16+p)) (pairs b * (16+p)), 15, 1⟩,
   ⟨max (2*l) (2*b), 13, 1⟩, ⟨max (4*l) (4*b), 13, 1⟩]

def queryPrice (N a t next : Nat) :=
  let den := N^t
  (2^128*(a-1)^t+den-1)/den + (t+1)*next

/-- A checked affine fold has direct numerator at most the opening price of 1024. -/
def levelPrices : List Level → List Price
  | [] => []
  | lv :: rest =>
    let (c,r,k,a,t,_) := lv
    let next := (rest.head?.map listAt).getD 0
    [⟨1024,7,k⟩, ⟨queryPrice (2^(c+r)) a t next,17,1⟩] ++
      (if rest.isEmpty then [⟨2,0,c⟩] else [⟨pairs next * c,15,1⟩]) ++ levelPrices rest

def prices (s : Schedule p) (b : Nat) :=
  frontPrices p ++ ringPrices p s.ℓ₀ b ++ levelPrices s.levels

def S (s : Schedule p) (b : Nat) : Nat :=
  ((prices s b).map (fun r => r.repetitions * r.numerator)).sum

noncomputable def ε (s : Schedule p) (b : Nat) : ℝ≥0∞ :=
  ⨆ r ∈ prices s b, (2 : ℝ≥0∞)⁻¹ ^ min r.work 64 * (r.numerator / (Fintype.card E : ℝ≥0∞))

private theorem front_cap {p : Nat} (hp : p ≤ 53) {m} (hm : m ∈ frontMoves p) :
    m.2.1 ≤ 2^67 := by
  have hpow : 2^p ≤ 2^53 := Nat.pow_le_pow_right (by decide) hp
  simp only [frontMoves, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    dsimp [ceilLog2] <;> first | lia | change 14+p+451+6-1 ≤ 2^67; lia | exact (by decide : 46 ≤ 2^67)

private theorem family_cap {p : Nat} (hp : p ≤ 53) (f : Family) {m}
    (hm : m ∈ familyMoves p f) : m.2.1 ≤ 2^67 := by
  unfold familyMoves at hm
  rcases List.mem_cons.mp hm with h | h
  · rw [h]; cases f <;> first | change p + 13 + 7 ≤ 2^67 | change p + 12 + 7 ≤ 2^67 | change p + 10 + 7 ≤ 2^67 | change p + 10 + 6 ≤ 2^67
    all_goals lia
  · obtain ⟨⟨w,i⟩,_,h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · rcases List.mem_singleton.mp h with rfl; exact (by decide : 3 ≤ 2^67)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> first | exact (by decide : 46 ≤ 2^67) | exact (by decide : 3 ≤ 2^67) | exact (by decide : 2 ≤ 2^67)

private theorem front_margin {p} (hp : p ≤ 53) {r : Price} (hr : r ∈ frontPrices p) : r.margin := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  have cap : m.2.1 ≤ 2^67 := by
    rcases List.mem_append.mp hm with hf | hf
    · exact front_cap hp hf
    · obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hf
      exact family_cap hp f h
  change m.2.1 ≤ 2^(min (grindingBits m.2.1) 64 + 3)
  rw [Nat.min_eq_left (grindingBits_le_sixtyFour cap)]
  exact le_two_pow_grindingBits _

theorem head_bounds {first mu rate lv rest} (h : check first mu rate (lv::rest) = true) :
    pairs (listAt lv) * mu ≤ 2^18 ∧
    (first = true → 513 * listAt lv ≤ 2^16) := by
  obtain ⟨c,r,k,a,t,ws⟩ := lv
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · exact h.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rintro rfl
    have hr := h.1.1.2
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr
    exact hr.2

private theorem query_margin {N a t next : Nat} (hN : 0 < N) (h : queryOK N a next t = true) :
    queryPrice N a t next ≤ 2^20 := by
  have den : 0 < N^t := pow_pos hN _
  have h' := of_decide_eq_true h
  change (a-1)^t*2^128 + (t+1)*next*N^t ≤ 2^20*N^t at h'
  let batch := (t+1)*next
  change (a-1)^t*2^128 + batch*N^t ≤ 2^20*N^t at h'
  have hb : batch ≤ 2^20 := Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans h') den
  have hc : 2^128*(a-1)^t ≤ (2^20-batch)*N^t := by
    rw [Nat.sub_mul, Nat.mul_comm (2^128)]
    exact Nat.le_sub_of_add_le h'
  have hd : (2^128*(a-1)^t + N^t-1)/N^t ≤ 2^20-batch := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul den,Nat.succ_mul]
    exact Nat.sub_one_lt_of_le (by positivity) (Nat.add_le_add_right hc _)
  exact (Nat.add_le_add_right hd batch).trans_eq (Nat.sub_add_cancel hb)

private theorem level_margin {first mu rate ls} (hc : check first mu rate ls = true) :
    ∀ r ∈ levelPrices ls, r.margin := by
  induction ls generalizing first mu rate with
  | nil => simp [check] at hc
  | cons lv rest ih =>
    obtain ⟨c,rate',k,a,t,ws⟩ := lv
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hq := query_margin (Nat.two_pow_pos _) hc.1.1.1.1.2
    intro row hrow
    simp only [levelPrices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with ((rfl | rfl) | hm) | hm
    · exact (by decide : 1024 ≤ 2^(min 7 64+3))
    · exact hq
    all_goals
      cases rest with
      | nil => first | solve | simp [levelPrices] at hm | obtain rfl := List.mem_singleton.mp hm; exact (by decide : 2 ≤ 2^(min 0 64+3))
      | cons next tail =>
        have hnext : check false c (rate'+k-(if first then 3 else 1)) (next::tail) = true := by
          by_cases h : c ≤ 5
          · simp [h] at hc
          · simpa only [h,ite_false] using hc.2
        first
        | exact ih hnext _ hm
        | obtain rfl := List.mem_singleton.mp hm
          exact (head_bounds hnext).1

theorem checked_depth_le {p} {s : Schedule p} (hs : Checked p s) : p ≤ 53 := by
  obtain ⟨ls⟩ := s
  cases ls with
  | nil => contradiction
  | cons lv rest =>
    obtain ⟨c,r,k,a,t,ws⟩ := lv
    simp only [Checked,check,Bool.and_eq_true,decide_eq_true_eq,ite_true] at hs
    obtain ⟨hk,hm,hr,_,hH,_⟩ := hs.1.1.1.1.1
    lia

theorem scaled_margin (N g : Nat) : N * 2^125 ≤ 2^(g+128) ↔ N ≤ 2^(g+3) := by
  rw [show g+128 = (g+3)+125 by lia,pow_add]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

theorem discount_of_scaled {N g : Nat} (h : N*2^125 ≤ 2^(g+128)) :
    (2:ℝ≥0∞)⁻¹^g * (N / (Fintype.card E : ℝ≥0∞)) ≤ εmsg :=
  discount_le _ _ ((scaled_margin N g).mp h)

theorem sharp_margin (n : Nat) (_hn : 1 ≤ n)
    (s : Schedule (depth n)) (hs : Checked (depth n) s) : ε s s.ℓ₀ ≤ 2⁻¹ ^ 125 := by
  apply iSup_le
  intro row
  apply iSup_le
  intro mem
  have bound : row.margin := by
    rcases List.mem_append.mp mem with front | whir
    · rcases List.mem_append.mp front with first | rings
      · exact front_margin (checked_depth_le hs) first
      · obtain ⟨ls⟩ := s
        cases ls with
        | nil => contradiction
        | cons lv rest =>
          have hb := head_bounds hs
          have hr := hb.2 rfl
          simp only [ringPrices,List.mem_cons,List.not_mem_nil,or_false, max_self] at rings
          rcases rings with rfl | rfl | rfl
          · exact hb.1
          · exact (Nat.mul_le_mul_right (listAt lv) (by decide : 2 ≤ 513)).trans hr
          · exact (Nat.mul_le_mul_right (listAt lv) (by decide : 4 ≤ 513)).trans hr
    · exact level_margin hs row whir
  exact discount_of_scaled ((scaled_margin _ _).mpr bound)

/-- The first fold has price 1024 and seven work bits. -/
theorem fold_margin {s : Schedule p} (hs : Checked p s) (b : Nat) :
    (2 : ℝ≥0∞)⁻¹ ^ 125 ≤ ε s b := by
  obtain ⟨ls⟩ := s
  cases ls with
  | nil => contradiction
  | cons lv rest =>
    obtain ⟨c,r,k,a,t,ws⟩ := lv
    let s : Schedule p := ⟨(c,r,k,a,t,ws)::rest⟩
    let row : Price := ⟨1024,7,k⟩
    have mem : row ∈ prices s b := by
      apply List.mem_append_right
      exact List.mem_append_left _ (List.mem_append_left _ (.head _))
    apply le_iSup_of_le row
    apply le_iSup_of_le mem
    change (2 : ℝ≥0∞)⁻¹ ^ 125 ≤ 2⁻¹ ^ 7 * (1024 / (Fintype.card E : ℝ≥0∞))
    rw [card_E]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_inv]

def scheduleFor (n : Nat) : Schedule (depth n) :=
  if 40 + depth n ≤ 64 then generated (depth n) else ⟨[]⟩

theorem schedule_on_tag {n} (hn : 1 ≤ n) (tag : 40 + depth n ≤ 64) :
    scheduleFor n = (profile n hn tag).val := by
  rw [scheduleFor, ite_eq_left tag]
  rfl

noncomputable def tagBound (n : Nat) (b : ℝ≥0∞) : ℝ≥0∞ :=
  if 40 + depth n ≤ 64 then b else 0

theorem sharp_margin_every_n (n : Nat) (hn : 1 ≤ n) :
    let s := scheduleFor n
    tagBound n (ε s s.ℓ₀) ≤ 2⁻¹ ^ 125 := by
  dsimp only
  by_cases tag : 40 + depth n ≤ 64
  · rw [schedule_on_tag hn tag, tagBound, ite_eq_left tag]
    exact sharp_margin n hn _ (profile n hn tag).property
  · simp [tagBound, tag]



end MldsaGkr
