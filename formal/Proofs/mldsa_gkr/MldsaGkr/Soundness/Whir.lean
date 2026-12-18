import MldsaGkr.Soundness.Program
import MldsaGkr.Soundness.Ledger

namespace MldsaGkr

variable {p : Nat}
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Whir.Sound
open LeanVM.Protocol.Whir
open Whir.Params

def codes (s : Schedule p) (i : Nat) :=
  mkCode ((witnessCodes s).getD i junkCert) (((config s).map (·.fold)).getD i 0)

theorem chain_checked {s : Schedule p} (hs : Checked p s) :
    chainChecks (16+p) (witnessCodes s) (config s) = true :=
  ((Bool.and_eq_true _ _).mp hs).2

theorem codes_at {s : Schedule p} {i : Nat}
    (hi : i < (witnessCodes s).length) (hj : i < (config s).length) :
    codes s i = mkCode (witnessCodes s)[i] (config s)[i].fold := by
  unfold codes
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map]

theorem codes_zero {s : Schedule p} {i : Nat} (hi : (config s).length ≤ i) :
    (codes s i).ℓ = 0 := by
  unfold codes
  rw [List.getD_eq_default ((config s).map (·.fold)) _ (by simpa using hi)]
  unfold mkCode
  split <;> rfl

theorem checked_ladder {s : Schedule p} (hs : Checked p s) :
    LadderOK (codes s) εmsg 0 (config s) :=
  ladderOK_of_chain _ (witnessCodes s) _ (16+p) 0 (chain_checked hs) fun j hj hj' => by
    rw [Nat.zero_add]
    exact codes_at hj hj'

noncomputable def roundBounds {s : Schedule p} (hs : Checked p s) (i : Nat) :
    RoundBounds (codes s i) εmsg := by
  have h := chain_levelFacts _ _ _ (chain_checked hs)
  by_cases hi : i < (config s).length
  · have hj : i < (witnessCodes s).length := by rw [h.1]; exact hi
    rw [codes_at hj hi]
    exact roundBoundsMk (h.2 i hj hi).choose_spec
  · exact roundBoundsZero _ (codes_zero (Nat.le_of_not_lt hi)) _

theorem descent_threshold {s : Schedule p} (hs : Checked p s) (i : Nat)
    (hi : 1 ≤ (codes s i).ℓ) : (codes s i).deg < (codes s i).A := by
  have facts := chain_levelFacts _ _ _ (chain_checked hs)
  have hk : i < (config s).length := by
    by_contra! h
    rw [codes_zero h] at hi
    omega
  have hj : i < (witnessCodes s).length := by rw [facts.1]; exact hk
  obtain ⟨_, F⟩ := facts.2 i hj hk
  rw [codes_at hj hk, (code_facts F.hR).2.2.2.2.1, (code_facts F.hR).2.2.1]
  exact Cert.D_lt_thrHi F.ok

/-- The root code selects the actual lanes, threshold, and Johnson list for this schedule. -/
structure RootFacts (s : Schedule p) : Prop where
  fold : (codes s 0).ℓ = laneBits
  columns : (codes s 0).κ = 16+p-laneBits
  rate : (codes s 0).R = 1
  start : (codes s 0).deg < (codes s 0).A
  height : 16+p-laneBits+1 ≤ 64
  gap : 2^(16+p-laneBits+1) * (2^(16+p-laneBits)-1) < ((codes s 0).A)^2
  list : s.ℓ₀ = Whir.jl (2^(16+p-laneBits+1)) ((codes s 0).A) (2^(16+p-laneBits)-1)

private theorem root_of {s : Schedule p} {v : Cert} {cfg : LeanVM.Parameters.Whir.Level}
    (F : LevelFacts (16+p) v cfg) (hf : cfg.fold = laneBits) (hr : cfg.logInvRate = 1)
    (hcode : codes s 0 = mkCode v cfg.fold) (hlist : s.ℓ₀ = listOf v) : RootFacts s := by
  have hκ : v.κ = 16+p-laneBits := by have := F.hκ; omega
  have hR : v.R = 1 := F.hrate.symm.trans hr
  obtain ⟨e1,e2,e3,_,e5,_⟩ := code_facts (ℓ := cfg.fold) F.hR
  refine ⟨?_, by rw [hcode,e1,hκ], by rw [hcode,e2,hR], ?_, ?_, ?_, ?_⟩
  · rw [hcode,mkCode_eq F.hR]; exact hf
  · rw [hcode,e5,e3]; exact Cert.D_lt_thrHi F.ok
  · rw [← hκ,← hR]; exact F.h64
  · rw [hcode,e3,← hκ,← congrArg (v.κ + ·) hR,pow_two]
    exact F.hgap
  · rw [hlist,hcode,e3,← hκ,← congrArg (v.κ + ·) hR]
    rfl

private theorem head_list (f : Level → Nat) (v : Level) (t : List Level) :
    (((v::t).head?).map f).getD 0 = f v := rfl

theorem root_facts {s : Schedule p} (hs : Checked p s) : RootFacts s := by
  obtain ⟨ls⟩ := s
  cases ls with
  | nil => contradiction
  | cons lv rest =>
    have F := check_level (first := true) (mu := 16+p) (rate := 1) (lv := lv) (rest := rest) hs
    have sh : (levelConfig lv).fold = laneBits ∧ (levelConfig lv).logInvRate = 1 := by
      obtain ⟨_,_,eq,hf,hr⟩ := root_geometry hs
      simp only [config,List.map_cons,List.cons.injEq] at eq
      rw [eq.1]
      exact ⟨hf,hr⟩
    apply root_of F sh.1 sh.2
    · rw [codes_at (by simp [witnessCodes]) (by simp [config])]
      simp [witnessCodes,config]
    · exact head_list listAt lv rest

theorem candidate_bound {s : Schedule p} (hs : Checked p s) (W : Word) :
    (Candidates (16+p) 1 ((codes s 0).A) W).Finite ∧
    (Candidates (16+p) 1 ((codes s 0).A) W).ncard ≤ s.ℓ₀ := by
  have F := root_facts hs
  have H := candidates_ncard_le (A := (codes s 0).A) (by change 6 ≤ 16+p; lia) F.height [(0,0,W)]
  refine ⟨H.1,H.2.trans ?_⟩
  rw [F.list]
  exact card_tlist_le_jl _ _ _ _ (by simpa only [pow_two] using F.gap)

end MldsaGkr
