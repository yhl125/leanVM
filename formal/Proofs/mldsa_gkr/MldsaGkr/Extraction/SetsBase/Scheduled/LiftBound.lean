import MldsaGkr.Extraction.SetsBase.Scheduled.Lift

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

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec Finset
open scoped ENNReal

variable (p : Params) (hp : Wide p)

def NoBadOKI (D : ExactDecoder) (n : ℕ) (dg : Digest) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∀ u seed tr s', extractorReplayI p hp (depth n) dg π (lookH ℓ₀) (lookF ℓ₀) = some u →
    (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ) (lookF ℓ) = some seed →
    replayU (lookF ℓ) (innerProgramCut p hp n dg) (startState π seed) = some ((true, tr), s') →
    NoBadTrace D (Soundness.SetsRom.codes p hp (depth n)) (rootWordsI (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u.roots)
      (innerKnown p hp (depth n) u.known) tr 0

noncomputable def nbTargetsI {α : Type} (D : ExactDecoder) (j : ℕ) (dg : α → Digest) (π : α → Proof)
    (w : α × Log) (ℓ : Log) (i : ℕ) : Option GrindTarget :=
  (nbDataI p hp j (dg w.1) (π w.1) w.2).bind fun d ↦ d.target p hp j D (wordsOfI w.2 d.u) ℓ i

noncomputable def nbIndicesI {α : Type} (j : ℕ) (dg : α → Digest) (π : α → Proof) (w : α × Log) : Finset (ℕ) :=
  match nbDataI p hp j (dg w.1) (π w.1) w.2 with
  | some _ => Finset.range (starts p hp j).length
  | none => ∅

noncomputable def nbWeightsI {α : Type} (j : ℕ) (dg : α → Digest) (π : α → Proof) (w : α × Log) (i : ℕ) : ℝ≥0∞ :=
  match nbDataI p hp j (dg w.1) (π w.1) w.2 with
  | some d => d.weight p hp j i
  | none => 0

theorem targetI_spec {α : Type} {D : ExactDecoder} {j : ℕ} (ok : DepthOK (variant p hp) j) {dg : α → Digest} {π : α → Proof} {w : α × Log}
    {l : Log} {i : ℕ} {g : GrindTarget}
    (h : nbTargetsI p hp D j dg π w l i = some g) :
    (∀ e, nbTargetsI p hp D j dg π w (l ++ [e]) i = some g) ∧
    i ∈ nbIndicesI p hp j dg π w ∧
    2⁻¹ ^ min g.bits 64 * g.bad.card * 2⁻¹ ^ 192 ≤ nbWeightsI p hp j dg π w i := by
  unfold nbTargetsI at h ⊢
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [nbIndicesI, nbWeightsI, hd, Option.bind_some]
  have hst : d.start = startOnI p hp (dg w.1) (π w.1) := by
    unfold nbDataI at hd
    obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hd
    rfl
  simp only [NBDataI.target] at h ⊢
  split_ifs at h ⊢ with hk
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s0, hs0, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨fun e ↦ ?_, mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1, ?_⟩
  · rw [hq, Option.bind_some]
    have hs0' : d.start (l ++ [e]) = some s0 := by
      rw [hst] at hs0 ⊢
      unfold startOnI at hs0 ⊢
      obtain ⟨seed, hseed, rfl⟩ := Option.map_eq_some_iff.mp hs0
      rw [innerSeed_run_append p hp hseed, Option.map_some]
    rw [hs0', Option.bind_some]
    exact skTarget_mono (fun x v hx ↦ lookF_append_of_some hx _) h
  · obtain ⟨-, hopA⟩ := sk_opsI p hp hq
    unfold skTarget at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hopA] at hop
    obtain rfl := Option.some.inj hop
    simp only [NBDataI.weight, hk, ↓reduceIte, opBits, Nat.zero_min, pow_zero, one_mul]
    gcongr
    exact_mod_cast card_badI_le p hp ok hd D (wordsOfI w.2 d.u) i r.1

theorem prEvent_logged2_noBadOKI_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (D : ExactDecoder) (n : ℕ) (ok : DepthOK (variant p hp) (depth n)) (dg : α → Digest) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail (Proof.Rom.Sets.innerSeeds p hp n (depth n)) w.2.2 ∧ ¬ NoBadOKI p hp D n (dg w.1.1) (π w.1.1) w.1.2 w.2.2)] ≤
      (WhirExt.liftErrorS (schedule (variant p hp) (depth n))) := by
  classical
  have hB : ∀ w₀, ∑ i ∈ nbIndicesI p hp (depth n) dg π w₀, nbWeightsI p hp (depth n) dg π w₀ i ≤ (WhirExt.liftErrorS (schedule (variant p hp) (depth n))) := by
    intro w₀
    rcases hd : nbDataI p hp (depth n) (dg w₀.1) (π w₀.1) w₀.2 with _ | d
    · simp [nbIndicesI, hd]
    · simp only [nbIndicesI, nbWeightsI, hd]
      exact sum_weightI_le p hp ok hd
  refine (prEvent_mono_of_support _ _ _ fun w _ h ↦ ?_).trans
    (prEvent_logged2_grindTargetsOn_le A V QV hV (nbIndicesI p hp (depth n) dg π) (nbTargetsI p hp D (depth n) dg π)
      (fun _ _ e _ _ _ h ↦ (targetI_spec p hp ok h).1 e) (fun _ _ _ _ _ h ↦ (targetI_spec p hp ok h).2.1)
      (nbWeightsI p hp (depth n) dg π) (fun _ _ _ _ _ h ↦ (targetI_spec p hp ok h).2.2) (WhirExt.liftErrorS (schedule (variant p hp) (depth n))) hB)
  rcases h with h | ⟨hf, hnb⟩
  · exact Or.inl h
  by_cases hpre : w.1.2 <+: w.2.2
  swap
  · exact Or.inl hpre
  right
  delta NoBadOKI Soundness.SetsRom.codes at hnb
  simp only [not_forall] at hnb
  obtain ⟨u, seed, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  obtain ⟨u', t, hu', -, ht, -⟩ := extractorReplayI_cut p hp ok hpre hseed hrep
  rw [hx] at hu'
  cases hu'
  have hd : nbDataI p hp (depth n) (dg w.1.1) (π w.1.1) w.1.2 =
      some ⟨startOnI p hp (dg w.1.1) (π w.1.1), u, t⟩ := by
    simp only [nbDataI, Option.bind_some, hx, ht, Option.map_some]
  have hTd : nbTargetsI p hp D (depth n) dg π w.1 = fun ℓ' i ↦
      NBDataI.target p hp (depth n) ⟨startOnI p hp (dg w.1.1) (π w.1.1), u, t⟩ D (wordsOfI w.1.2 u) ℓ' i := by
    funext ℓ' i
    simp only [nbTargetsI, hd, Option.bind_some]
  rw [hTd]
  exact hitPast_of_not_noBadI p hp D ok hf hpre hd hseed hrep hnb

end MldsaGkr.Extraction.SetsBase.Scheduled
