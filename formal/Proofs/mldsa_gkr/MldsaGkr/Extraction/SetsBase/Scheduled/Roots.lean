import MldsaGkr.Extraction.SetsBase.Scheduled.Replay
import MldsaGkr.Extraction.SetsBase.Roots
import MldsaGkr.Extraction.Scheduled.Roots

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Profiles (suffixSchedule schedule)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

def rootCount (j : ℕ) := (config (suffixSchedule (variant p hp) j)).length

private theorem foldRoots (k : ℕ) : (skFolds k).countP isCommitOp = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [skFolds_succ, List.countP_append, ih]; rfl

private theorem openingRoots (mu i a : ℕ) (ls : List Whir.Level) :
    (skLevels mu i a ls).countP isCommitOp = ls.length - 1 := by
  match ls with
  | [] => rfl
  | [l] => simp [skLevels, foldRoots, List.countP_replicate, isCommitOp]
  | l :: m :: rest =>
    simp only [skLevels, List.countP_append, foldRoots, Nat.zero_add,
      openingRoots mu (i+1) (a+l.fold) (m::rest)]
    simp [skMidTail, skGrind, Whir.queryGrindingBits, List.countP_cons, List.countP_replicate, isCommitOp, Nat.add_comm]
termination_by ls.length

theorem skInner_roots {j : ℕ} (ok : DepthOK (variant p hp) j) :
    (skInner p hp j).countP isCommitOp = rootCount p hp j := by
  have hr : ((Verifier.Sets.reduceOps (variant p hp) j).map opOf).countP isCommitOp = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨op, ho, rfl⟩ := List.mem_map.mp ha
    have h := plain_reduceOps p hp ok op ho
    cases op <;> first | exact Bool.false_ne_true | exact (h.1 _ _ rfl).elim
  have ho : 1 + (WhirExt.skWhirS (suffixSchedule (variant p hp) j)).countP isCommitOp = rootCount p hp j := by
    obtain ⟨lv, rest, hc, _⟩ := Profiles.root_geometry (variant p hp) ok.1 (Proof.Sets.depth_le ok)
    change config (suffixSchedule (variant p hp) j) = lv :: rest at hc
    delta WhirExt.skWhirS
    rw [openingRoots, rootCount, hc]
    simp [Nat.add_comm]
  simpa [skInner, skFront, WhirExt.Sets.skFront_root p hp ok, List.countP_append, List.countP_cons, hr, isCommitOp, Nat.add_comm] using ho

def replayRootsI (j : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) : List Digest256 :=
  ((extractorReplayI p hp j dg π (lookH ℓ₀) (lookF ℓ₀)).map fun u ↦ (u.roots.map (·.1)).take (rootCount p hp j)).getD []

theorem length_replayRootsI_le (j : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) :
    (replayRootsI p hp j dg π ℓ₀).length ≤ rootCount p hp j := by
  unfold replayRootsI
  cases extractorReplayI p hp j dg π (lookH ℓ₀) (lookF ℓ₀) <;> simp

def RootsAnsweredI (j : ℕ) (dg : Digest) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∃ r ∈ replayRootsI p hp j dg π ℓ₀, ∃ x, .inl (x, r) ∈ ℓ.drop ℓ₀.length

/-- Keep the finite sums abstract when reasoning about the digest space. -/
private theorem avgRoots {γ : Type} [Fintype γ] [Nonempty γ] {R : List γ} {k : ℕ}
    {f : γ → ℝ≥0∞} {c : ℝ≥0∞} (hc : Fintype.card γ = 2 ^ 256) (hR : R.length ≤ k)
    (step : ∀ u, f u ≤ ind (u ∈ R) + c) :
    (∑ u, f u) / Fintype.card γ ≤ c + k * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ u : γ, ind (u ∈ R) ≤ k := by
    calc ∑ u : γ, ind (u ∈ R) ≤ ∑ u : γ, (R.map fun r ↦ ind (u = r)).sum := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le R fun r ↦ u = r)
      _ = (R.map fun r ↦ ∑ u : γ, ind (u = r)).sum := sum_list_sum_comm R fun r u ↦ ind (u = r)
      _ ≤ R.length * 1 := list_sum_le _ _ _ fun r _ ↦
          sum_ind_le_one fun a b ha hb ↦ ha.trans hb.symm
      _ ≤ k := by rw [mul_one]; exact_mod_cast hR
  rw [add_comm]
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ step u) _).trans ?_
  rw [avg_add_const, hc, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  gcongr

theorem prEvent_logged2_rootsI_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (pDepth : ℕ) (dg : α → Digest) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨ RootsAnsweredI p hp pDepth (dg w.1.1) (π w.1.1) w.1.2 w.2.2] ≤
      QV * (rootCount p hp pDepth * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun pair _ ↦ ?_
  rw [prEvent_map]
  set R := replayRootsI p hp pDepth (dg pair.1) (π pair.1) pair.2 with hRdef
  have hR : R.length ≤ (rootCount p hp pDepth) := length_replayRootsI_le p hp _ _ _ _
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ x, .inl (x, r) ∈ ℓ.drop pair.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop pair.2.length ⊆ ℓ.drop pair.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hΦ : LogFreshStepBound Φ ((rootCount p hp pDepth) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ R) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact Or.inl ⟨r, hr, x, hx⟩
        · rw [List.mem_singleton] at hx
          cases hx
          exact Or.inr hr
      exact avgRoots card_digest hR hstep
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact ⟨r, hr, x, hx⟩
        · simp at hx
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V pair.1) QV (hV pair.1) pair.2
    (fun _ ℓ ↦ ¬ pair.2 <+: ℓ ∨ RootsAnsweredI p hp pDepth (dg pair.1) (π pair.1) pair.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ pair.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, ind]

end MldsaGkr.Extraction.SetsBase.Scheduled
