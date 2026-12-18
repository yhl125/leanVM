import MldsaGkr.FrontWork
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
open LeanVM.Protocol.Whir.Params
set_option maxRecDepth 4096

def adaptive (m : String × Nat × Nat) : Price := ⟨m.2.1, grindingBits m.2.1, m.2.2⟩

def frontPrices (p : Nat) : List Price :=
  ((frontMoves p) ++ [Family.eightButterflies, .fourButterflies, .oneButterfly, .pw].flatMap (familyMoves p)).map adaptive

def ringPrices (p l b : Nat) : List Price :=
  [⟨max (pairs l * (16+p)) (pairs b * (16+p)), 0, 1⟩,
   ⟨max (6*l) (6*b), 0, 1⟩]

def prices (s : Schedule p) (b : Nat) :=
  frontPrices p ++ ringPrices p s.ℓ₀ b ++ levelPrices s.levels

def S (s : Schedule p) (b : Nat) : Nat :=
  ((prices s b).map (fun r => r.repetitions * r.numerator)).sum

noncomputable def ε (s : Schedule p) (b : Nat) : ℝ≥0∞ :=
  ⨆ r ∈ prices s b, (2 : ℝ≥0∞)⁻¹ ^ min r.work 64 * (r.numerator / (Fintype.card E : ℝ≥0∞))

private theorem front_cap {p : Nat} (hp : p ≤ 24) {m} (hm : m ∈ frontMoves p) :
    m.2.1 ≤ 2^64 := by
  have hpow : 2^p ≤ 2^24 := Nat.pow_le_pow_right (by decide) hp
  simp only [frontMoves, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    dsimp [ceilLog2] <;> first | lia | change 1+(14+p+451+6-1) ≤ 2^64; lia | exact (by decide : 92 ≤ 2^64)

private theorem family_cap {p : Nat} (hp : p ≤ 24) (f : Family) {m}
    (hm : m ∈ familyMoves p f) : m.2.1 ≤ 2^64 := by
  unfold familyMoves at hm
  rcases List.mem_cons.mp hm with h | h
  · rw [h]; cases f <;> first | change p + 13 + 7 ≤ 2^64 | change p + 12 + 7 ≤ 2^64 | change p + 10 + 7 ≤ 2^64 | change p + 10 + 6 ≤ 2^64
    all_goals lia
  · obtain ⟨⟨w,i⟩,_,h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · rcases List.mem_singleton.mp h with rfl; exact (by decide : 3 ≤ 2^64)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact (by decide : 92 ≤ 2^64)
      · exact (by decide : 3 ≤ 2^64)
      · exact (by decide : 3 ≤ 2^64)
      · change operand p f i ≤ 2^64
        cases f <;> simp only [operand] <;> first | omega | split <;> omega

private theorem front_margin {p} (hp : p ≤ 24) {r : Price} (hr : r ∈ frontPrices p) : r.margin := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  have cap : m.2.1 ≤ 2^64 := by
    rcases List.mem_append.mp hm with hf | hf
    · exact front_cap hp hf
    · obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hf
      exact family_cap hp f h
  exact cap

theorem head_bounds {first mu rate lv rest} (h : check first mu rate (lv::rest) = true) :
    pairs (listAt lv) * mu ≤ 2^64 ∧
    (first = true → 513 * listAt lv ≤ 2^64) := by
  obtain ⟨c,r,k,a,t,e,s⟩ := lv
  have geom := ((Bool.and_eq_true _ _).mp h).1
  simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at geom
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hL,hP⟩ := geom.1.1
  exact ⟨hP,fun _ => by lia⟩

theorem check_tail {first mu rate lv next tail} (h : check first mu rate (lv::next::tail) = true) :
    check false lv.1 (lv.2.1 + 3) (next::tail) = true := by
  obtain ⟨c,r,k,a,t,e,s⟩ := lv
  obtain ⟨geom,chain⟩ := (Bool.and_eq_true _ _).mp h
  rw [geometry] at geom
  have cont := ((Bool.and_eq_true _ _).mp geom).2
  rw [check, Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · split at cont
    · contradiction
    · exact cont
  · simp only [List.map_cons,chainChecks,Bool.and_eq_true] at chain
    exact chain.2

theorem check_level {first mu rate lv rest} (h : check first mu rate (lv::rest) = true) :
    LevelFacts mu (levelCert lv) (levelConfig lv) :=
  levelFacts_of (levelChecks_of_chain ((Bool.and_eq_true _ _).mp h).2)

private theorem level_margin {first mu rate ls} (hc : check first mu rate ls = true) :
    ∀ r ∈ levelPrices ls, r.margin := by
  cases ls with
  | nil => cases hc
  | cons lv rest =>
    obtain ⟨c,r,k,a,t,e,s⟩ := lv
    have geom := ((Bool.and_eq_true _ _).mp hc).1
    rw [geometry] at geom
    have audit := ((Bool.and_eq_true _ _).mp geom).1
    have h := ((Bool.and_eq_true _ _).mp audit).2
    intro row hr
    unfold Price.margin
    exact of_decide_eq_true (List.all_eq_true.mp h row hr)

theorem checked_depth_le {p} {s : Schedule p} (hs : Checked p s) : p ≤ 53 := by
  obtain ⟨ls⟩ := s
  cases ls with
  | nil => cases hs
  | cons lv rest =>
    obtain ⟨c,r,k,a,t,e,s⟩ := lv
    have geom := ((Bool.and_eq_true _ _).mp hs).1
    simp only [geometry,Bool.and_eq_true,decide_eq_true_eq,ite_true] at geom
    obtain ⟨hk,hm,hr,_,hH,_⟩ := geom.1.1
    clear * - hk hm hr hH
    omega

theorem scaled_margin (N g : Nat) : N * 2^128 ≤ 2^(g+192) ↔ N ≤ 2^(g+64) := by
  rw [show g+192 = (g+64)+128 by lia,pow_add]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

theorem discount_of_scaled {N g : Nat} (h : N*2^128 ≤ 2^(g+192)) :
    (2:ℝ≥0∞)⁻¹^g * (N / (Fintype.card E : ℝ≥0∞)) ≤ εmsg :=
  discount_le _ _ ((scaled_margin N g).mp h)

private theorem ring_cap {p L : Nat} (h : pairs L * (16+p) ≤ 2^64)
    (hl : 513 * L ≤ 2^64) {row} (hr : row ∈ ringPrices p L L) : Price.margin row := by
  simp only [ringPrices,List.mem_cons,List.not_mem_nil,or_false, max_self] at hr
  rcases hr with rfl | rfl
  · exact h
  · exact (Nat.mul_le_mul_right L (by decide : 6 ≤ 513)).trans hl

private theorem onHead (f : Level → Nat) {mu : Nat} {ls : List Level} (hs : check true mu 1 ls = true)
    (P : Nat → Prop) (h : ∀ lv t, check true mu 1 (lv::t) = true → P (f lv)) :
    P ((ls.head?.map f).getD 0) := by
  cases ls with
  | nil => cases hs
  | cons lv t => exact h lv t hs

private theorem root_cap {mu lv rest} (hs : check true mu 1 (lv::rest) = true) :
    pairs (listAt lv) * mu ≤ 2^64 ∧ 513 * listAt lv ≤ 2^64 :=
  ⟨(head_bounds hs).1, (head_bounds hs).2 rfl⟩

theorem initial_bounds {p} {s : Schedule p} (hs : Checked p s) :
    pairs s.ℓ₀ * (16+p) ≤ 2^64 ∧ 513 * s.ℓ₀ ≤ 2^64 :=
  onHead listAt (mu := 16+p) (ls := s.levels) hs
    (fun x => pairs x * (16+p) ≤ 2^64 ∧ 513 * x ≤ 2^64) fun _ _ h => root_cap h

theorem all_prices {p : Nat} (tag : p ≤ 24) {s : Schedule p} (hs : Checked p s)
    {row : Price} (mem : row ∈ prices s s.ℓ₀) : row.margin := by
  have h := initial_bounds hs
  have hc := level_margin (first := true) (mu := 16+p) (rate := 1) (ls := s.levels) hs
  unfold prices at mem
  rcases List.mem_append.mp mem with front | whir
  · rcases List.mem_append.mp front with first | rings
    · exact front_margin tag first
    · exact ring_cap h.1 h.2 rings
  · exact hc row whir

theorem sharp_margin (n : Nat) (_hn : 1 ≤ n) (tag : 40 + depth n ≤ 64)
    (s : Schedule (depth n)) (hs : Checked (depth n) s) : ε s s.ℓ₀ ≤ 2⁻¹ ^ 128 := by
  have ht : depth n ≤ 24 := by omega
  unfold ε
  refine iSup_le fun row => iSup_le fun mem => ?_
  exact discount_le (min row.work 64) row.numerator (all_prices ht hs mem)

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
    tagBound n (ε s s.ℓ₀) ≤ 2⁻¹ ^ 128 := by
  dsimp only
  by_cases tag : 40 + depth n ≤ 64
  · rw [schedule_on_tag hn tag, tagBound, ite_eq_left tag]
    exact sharp_margin n hn tag _ (profile n hn tag).property
  · simp [tagBound, tag]



end MldsaGkr
