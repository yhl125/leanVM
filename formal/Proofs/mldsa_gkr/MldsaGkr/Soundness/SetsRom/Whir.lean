import MldsaGkr.Soundness.SetsRom.Program
import MldsaGkr.Soundness.SetsRom.Ledger
import MldsaGkr.Proof.Opening.Sets.Claims
import MldsaGkr.Soundness.Whir

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params

variable (p : Params) (hp : Wide p) {d : Nat}

abbrev codes (d : Nat) := MldsaGkr.codes (Profiles.schedule (variant p hp) d)

/-- Only the WHIR suffix changes indices. Its levels and total log are identical. -/
theorem suffix_checked (ok : DepthOK (variant p hp) d) :
    Checked (d+1) (Profiles.suffixSchedule (variant p hp) d) := by
  delta Checked
  rw [show 16+(d+1) = 17+d by omega]
  exact Proof.Opening.Sets.scheduled_admissible p hp ok

theorem chain_checked (ok : DepthOK (variant p hp) d) :
    chainChecks (17+d) (witnessCodes p hp d) (config (Profiles.schedule (variant p hp) d)) = true :=
  ((Bool.and_eq_true _ _).mp (Proof.Opening.Sets.scheduled_admissible p hp ok)).2

theorem codes_at {i : Nat} (hi : i < (witnessCodes p hp d).length)
    (hj : i < (config (Profiles.schedule (variant p hp) d)).length) :
    codes p hp d i = mkCode (witnessCodes p hp d)[i] (config (Profiles.schedule (variant p hp) d))[i].fold :=
  MldsaGkr.codes_at hi hj

theorem codes_zero {i : Nat} (hi : (config (Profiles.schedule (variant p hp) d)).length ≤ i) :
    (codes p hp d i).ℓ = 0 :=
  MldsaGkr.codes_zero hi

theorem checked_ladder (ok : DepthOK (variant p hp) d) :
    LadderOK (codes p hp d) εmsg 0 (config (Profiles.schedule (variant p hp) d)) :=
  MldsaGkr.checked_ladder (s := Profiles.suffixSchedule (variant p hp) d) (suffix_checked p hp ok)

noncomputable def roundBounds (ok : DepthOK (variant p hp) d) (i : Nat) :
    RoundBounds (codes p hp d i) εmsg :=
  MldsaGkr.roundBounds (suffix_checked p hp ok) i

theorem descent_threshold (ok : DepthOK (variant p hp) d) (i : Nat) (hi : 1 ≤ (codes p hp d i).ℓ) :
    (codes p hp d i).deg < (codes p hp d i).A :=
  MldsaGkr.descent_threshold (suffix_checked p hp ok) i hi

structure RootFacts (d : Nat) : Prop where
  fold : (codes p hp d 0).ℓ = laneBits
  columns : (codes p hp d 0).κ = 17+d-laneBits
  rate : (codes p hp d 0).R = 1
  start : (codes p hp d 0).deg < (codes p hp d 0).A
  height : 17+d-laneBits+1 ≤ 64
  gap : 2^(17+d-laneBits+1) * (2^(17+d-laneBits)-1) < ((codes p hp d 0).A)^2
  list : (Profiles.schedule (variant p hp) d).ℓ₀ =
    Whir.jl (2^(17+d-laneBits+1)) ((codes p hp d 0).A) (2^(17+d-laneBits)-1)

theorem root_facts (ok : DepthOK (variant p hp) d) : RootFacts p hp d := by
  have F := MldsaGkr.root_facts (suffix_checked p hp ok)
  refine ⟨F.fold,?_,F.rate,F.start,?_,?_,?_⟩
  all_goals rw [show 17+d = 16+(d+1) by omega]
  · exact F.columns
  · exact F.height
  · exact F.gap
  · exact F.list

theorem candidate_bound (ok : DepthOK (variant p hp) d) (W : Word) :
    (Candidates (17+d) 1 ((codes p hp d 0).A) W).Finite ∧
    (Candidates (17+d) 1 ((codes p hp d 0).A) W).ncard ≤ (Profiles.schedule (variant p hp) d).ℓ₀ := by
  rw [show 17+d = 16+(d+1) by omega]
  exact MldsaGkr.candidate_bound (suffix_checked p hp ok) W

end MldsaGkr.Soundness.SetsRom
