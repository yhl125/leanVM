import MldsaGkr.Extraction.Scheduled.Replay
import MldsaGkr.Extraction.Roots

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

def rootCount (p : ℕ) := (config (generated p)).length

private theorem foldRoots (k : ℕ) : (skFoldRounds k).countP isCommitOp = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [skFoldRounds, List.countP_append, ih]; rfl

private theorem openingRoots (mu i a : ℕ) (ls : List Whir.Level) :
    (skLevels mu i a ls).countP isCommitOp = ls.length - 1 := by
  match ls with
  | [] => rfl
  | [l] => simp [skLevels, foldRoots, List.countP_replicate, isCommitOp]
  | l :: m :: rest =>
    simp only [skLevels, List.countP_append, foldRoots, Nat.zero_add,
      openingRoots mu (i+1) (a+l.fold) (m::rest)]
    simp [skMidTail, skGrind, Whir.oodGrindingBits, Whir.queryGrindingBits, List.countP_cons, List.countP_replicate, isCommitOp, Nat.add_comm]
termination_by ls.length

theorem skInner_roots {p : ℕ} (hi : p ≤ 24) (hs : Checked p (generated p)) :
    (skInner p).countP isCommitOp = rootCount p := by
  have hr : ((reduceOps p).map opOf).countP isCommitOp = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨op, ho, rfl⟩ := List.mem_map.mp ha
    have h := plain_reduceOps (hi.trans (by decide)) op ho
    cases op <;> simp_all [opOf, isCommitOp]
  have ho : 1 + (WhirExt.skWhirS (generated p)).countP isCommitOp = rootCount p := by
    obtain ⟨lv, rest, hc, _⟩ := root_geometry hs
    rw [WhirExt.skWhirS, openingRoots, rootCount, hc]
    simp [Nat.add_comm]
  simpa [skInner, skFront, WhirExt.skFront_root hs, List.countP_append, List.countP_cons, hr, isCommitOp, Nat.add_comm] using ho

def replayRootsI (p : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) : List Digest256 :=
  ((extractorReplayI p dg π (lookH ℓ₀) (lookF ℓ₀)).map fun u ↦ (u.roots.map (·.1)).take (rootCount p)).getD []

theorem length_replayRootsI_le (p : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) :
    (replayRootsI p dg π ℓ₀).length ≤ rootCount p := by
  unfold replayRootsI
  cases extractorReplayI p dg π (lookH ℓ₀) (lookF ℓ₀) <;> simp

def RootsAnsweredI (p : ℕ) (dg : Digest) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∃ r ∈ replayRootsI p dg π ℓ₀, ∃ x, .inl (x, r) ∈ ℓ.drop ℓ₀.length

theorem prEvent_logged2_rootsI_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (pDepth : ℕ) (dg : α → Digest) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨ RootsAnsweredI pDepth (dg w.1.1) (π w.1.1) w.1.2 w.2.2] ≤
      QV * (rootCount pDepth * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  set R := replayRootsI pDepth (dg p.1) (π p.1) p.2 with hRdef
  have hR : R.length ≤ (rootCount pDepth) := length_replayRootsI_le _ _ _ _
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (∃ r ∈ R, ∃ x, .inl (x, r) ∈ ℓ.drop p.2.length)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hsum : ∑ u : Digest256, ind (u ∈ R) ≤ (rootCount pDepth) := by
    calc ∑ u : Digest256, ind (u ∈ R) ≤ ∑ u : Digest256, (R.map fun r ↦ ind (u = r)).sum := by
          gcongr with u
          exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le R fun r ↦ u = r)
      _ = (R.map fun r ↦ ∑ u : Digest256, ind (u = r)).sum := sum_list_sum_comm R fun r u ↦ ind (u = r)
      _ ≤ R.length * 1 := list_sum_le _ _ _ fun r _ ↦
          sum_ind_le_one fun a b ha hb ↦ ha.trans hb.symm
      _ ≤ (rootCount pDepth) := by rw [mul_one]; exact_mod_cast hR
  have hΦ : LogFreshStepBound Φ ((rootCount pDepth) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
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
      calc (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest256
          ≤ (∑ u, (ind (u ∈ R) + Φ ℓ)) / Fintype.card Digest256 := by
            gcongr with u
            exact hstep u
        _ = (∑ u, ind (u ∈ R)) / Fintype.card Digest256 + Φ ℓ := avg_add_const _ _
        _ ≤ (rootCount pDepth) * (2 ^ 256 : ℝ≥0∞)⁻¹ + Φ ℓ := by
            gcongr
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
            gcongr
        _ = Φ ℓ + (rootCount pDepth) * (2 ^ 256 : ℝ≥0∞)⁻¹ := add_comm _ _
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨r, hr, x, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact ⟨r, hr, x, hx⟩
        · simp at hx
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ RootsAnsweredI pDepth (dg p.1) (π p.1) p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, ind]

end MldsaGkr.Extraction.Scheduled
