import MldsaGkr.Soundness.Program
import MldsaGkr.Soundness.Ledger

namespace MldsaGkr

variable {p : Nat}
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Whir.Sound
open LeanVM.Protocol.Whir
open Whir.Params

private theorem six_eq (c d e j : Nat) :
    six c d e j = AffineCombiner.sixSum c d e j := by
  simp [six,AffineCombiner.sixSum]

private theorem checked_fold {c r k a j m D B : Nat} (hk : k ≤ a) (hj : j < k)
    (hf : foldOK (2^(c+r)) (2^c-1+k) (a-k+j+1) (m,D,B) = true) :
    AffineCombiner.foldRoundOK c r k a (j+1) m D B 1024 = true := by
  have hA : AffineCombiner.roundA k a (j+1) = a-k+j+1 := by unfold AffineCombiner.roundA; lia
  simp only [foldOK,decide_eq_true_eq] at hf
  simp only [AffineCombiner.foldRoundOK,AffineCombiner.admissibleFast,hA,AffineCombiner.roundN,
    AffineCombiner.roundD,AffineCombiner.bigM,Bool.and_eq_true,decide_eq_true_eq]
  obtain ⟨hd,ha,hm,hM,hB,hBa,hgap,hs,hpairs,hinterp,hlist,hbudget⟩ := hf
  simp only [pow_two] at hgap hs
  simp only [← six_eq, Nat.cast_min, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one, Nat.sub_sub]
  simp only [Nat.cast_min, Nat.cast_add, Nat.sub_sub] at hinterp hbudget
  split_ands
  all_goals first | assumption | apply decide_eq_true; assumption


private theorem level_of_check {first mu rate c r k a t ws rest}
    (h : check first mu rate ((c,r,k,a,t,ws)::rest) = true) :
    levelChecks mu (c,r,k,a,ws) ⟨k,r,t⟩ = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,hm,_,hr,hH,hk,hkc,hstart,_,hgap,hw,_,_,_⟩ := h.1.1.1.1.1
  have hka : k < a := by lia
  have folds : AffineCombiner.levelOK 1024 (c,r,k,a,ws) = true := by
    simp only [AffineCombiner.levelOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨hw,?_⟩
    intro ⟨⟨m,D,B⟩,j⟩ hmem
    have hj := List.snd_lt_of_mem_zipIdx hmem
    exact checked_fold hka.le (by lia) (List.all_eq_true.mp h.1.2 _ hmem)
  have hq := of_decide_eq_true h.1.1.1.1.2
  have scale : (a-1)^t * 2^108 ≤ (2^(c+r))^t := by
    apply Nat.le_of_mul_le_mul_right (c := 2^20) _ (Nat.two_pow_pos _)
    rw [Nat.mul_assoc, show 2^108 * 2^20 = 2^128 by decide, Nat.mul_comm ((2^(c+r))^t)]
    exact (Nat.le_add_right _ _).trans hq
  simp only [levelChecks,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm.symm,trivial⟩,trivial⟩,hH⟩,hr⟩,hk⟩,hkc⟩,hka⟩,folds⟩,scale⟩,
    by simpa only [pow_two] using hgap⟩

def codes (s : Schedule p) (i : Nat) := mkCode ((witnessCodes s).getD i junkLv)

private theorem chain_checked {first mu rate ls} (hs : check first mu rate ls = true) :
    chainChecks mu (witnessCodes (⟨ls⟩ : Schedule p)) (config (⟨ls⟩ : Schedule p)) = true := by
  induction ls generalizing first mu rate with
  | nil => contradiction
  | cons lv rest ih =>
    obtain ⟨c,r,k,a,t,ws⟩ := lv
    have hl := level_of_check hs
    cases rest with
    | nil => exact hl
    | cons next tail =>
      have orig := hs
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hs
      have hc : 5 < c := by by_contra! h; simp [h] at hs
      have restOK : check false c (r+k-(if first then 3 else 1)) (next::tail) = true := by
        exact (ite_eq_right (Nat.not_le_of_lt hc) ▸ hs.2 : _)
      obtain ⟨cc,rr,kk,aa,tt,ww⟩ := next
      have hO := head_bounds restOK
      have hQ := of_decide_eq_true hs.1.1.1.1.2
      simp only [witnessCodes,config,List.map_cons,chainChecks,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨hl,by change _ ≤ (2^(c+r))^t * 2^20; rw [Nat.mul_comm _ (2^20)]; exact hQ⟩,
        by rw [Nat.choose_two_right]; exact hO.1⟩,by lia⟩,ih restOK⟩

theorem checked_ladder {s : Schedule p} (hs : Checked p s) :
    LadderOK (codes s) εmsg 0 (config s) :=
  ladderOK_of_chain _ (witnessCodes s) _ (16+p) 0 (chain_checked hs) fun j hj => by
    simp only [codes,Nat.zero_add,List.getD_eq_getElem _ _ hj]

noncomputable def roundBounds {s : Schedule p} (hs : Checked p s) (i : Nat) :
    RoundBounds (codes s i) εmsg := by
  let lv := (witnessCodes s).getD i junkLv
  have valid : AffineCombiner.levelOK AffineCombiner.foldBudget lv = true ∧ lv.2.2.1 < lv.2.2.2.1 := by
    unfold lv
    by_cases hi : i < (witnessCodes s).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact chain_mem (witnessCodes s) (config s) _ (chain_checked hs) _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by lia)]
      decide
  exact roundBoundsOf lv valid.1 valid.2

private theorem descent_each {ls first mu rate} (hs : check first mu rate ls = true) :
    ∀ lv ∈ witnessCodes (⟨ls⟩ : Schedule p), degOf lv + 3 + lv.2.2.1 ≤ lv.2.2.2.1 + 1 := by
  induction ls generalizing first mu rate with
  | nil => contradiction
  | cons lv rest ih =>
    obtain ⟨c,r,k,a,t,ws⟩ := lv
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := hs.1.1.1.1.1
      change 2^c-1+k+3+k ≤ a+1
      have hde : 1 ≤ 2^c := Nat.two_pow_pos _
      lia
    · cases rest with
      | nil => contradiction
      | cons y ys =>
        have hc : ¬ c ≤ 5 := by intro h; simp [h] at hs
        exact ih (ite_eq_right hc ▸ hs.2) x h

theorem descent_threshold {s : Schedule p} (hs : Checked p s) (i j : Nat)
    (hj : 1 ≤ j) (hj' : j ≤ (codes s i).ℓ) :
    (codes s i).deg + 3 ≤ (codes s i).thr j := by
  unfold codes at hj' ⊢
  by_cases hi : i < (witnessCodes s).length
  · rw [List.getD_eq_getElem _ _ hi] at hj' ⊢
    have h := descent_each (p := p) hs _ (List.getElem_mem hi)
    let lv := (witnessCodes s)[i]
    by_cases hm : lv.1 + lv.2.1 ≤ 64 ∧ 1 ≤ lv.2.1
    · rw [mkCode_eq hm] at hj' ⊢
      simp only [LevelCode.deg,LevelCode.thr] at hj' ⊢
      change degOf lv + 3 + lv.2.2.1 ≤ lv.2.2.2.1 + 1 at h
      unfold degOf at h
      lia
    · change j ≤ (mkCode lv).ℓ at hj'
      simp [mkCode,hm] at hj'
      lia
  · rw [List.getD_eq_default _ _ (by lia)] at hj'
    simp [mkCode,junkLv] at hj'
    lia

/-- The root code selects the actual lanes, threshold, and Johnson list for this schedule. -/
structure RootFacts (s : Schedule p) : Prop where
  fold : (codes s 0).ℓ = laneBits
  columns : (codes s 0).κ = 16+p-laneBits
  rate : (codes s 0).R = 1
  start : (codes s 0).deg < (codes s 0).thr 0
  height : 16+p-laneBits+1 ≤ 64
  gap : 2^(16+p-laneBits+1) * (2^(16+p-laneBits)-1+laneBits) < ((codes s 0).thr 0)^2
  list : s.ℓ₀ = Whir.jl (2^(16+p-laneBits+1)) ((codes s 0).thr 0) (2^(16+p-laneBits)-1+laneBits)

theorem root_facts {s : Schedule p} (hs : Checked p s) : RootFacts s := by
  obtain ⟨ls⟩ := s
  cases ls with
  | nil => contradiction
  | cons lv rest =>
    obtain ⟨c,r,k,a,t,ws⟩ := lv
    simp only [Checked,check,Bool.and_eq_true,decide_eq_true_eq,ite_true] at hs
    obtain ⟨hk,hm,hr,hr1,h64,_,_,hg,_,hgap,_⟩ := hs.1.1.1.1.1
    subst k; subst r
    have dim : 16+p-6 = c := by lia
    let s : Schedule p := ⟨(c,1,6,a,t,ws)::rest⟩
    have hcode : codes s 0 = ⟨c,1,6,a,h64,hr1⟩ := mkCode_eq (lv := (c,1,6,a,ws)) ⟨h64,hr1⟩
    change RootFacts s
    refine ⟨by rw [hcode], by rw [hcode]; exact dim.symm, by rw [hcode],
      ?_, by change 16+p-6+1 ≤ 64; lia, ?_, ?_⟩
    · rw [hcode]; change 2^c-1+6 < a-6; lia
    · rw [hcode]; change 2^(16+p-6+1)*(2^(16+p-6)-1+6) < (a-6)^2; rwa [dim]
    · rw [hcode]; change jl (2^(c+1)) (a-6) (2^c-1+6) = Whir.jl (2^(16+p-6+1)) (a-6) (2^(16+p-6)-1+6)
      rw [dim]; rfl

theorem candidate_bound {s : Schedule p} (hs : Checked p s) (W : Word) :
    (Candidates (16+p) 1 ((codes s 0).thr 0) W).Finite ∧
    (Candidates (16+p) 1 ((codes s 0).thr 0) W).ncard ≤ s.ℓ₀ := by
  have F := root_facts hs
  have H := candidates_ncard_le (A := (codes s 0).thr 0) (by change 6 ≤ 16+p; lia) F.height [(0,0,W)]
  refine ⟨H.1,H.2.trans ?_⟩
  rw [F.list]
  exact card_tlist_le_jl _ _ _ _ (by simpa only [pow_two] using F.gap)

end MldsaGkr
