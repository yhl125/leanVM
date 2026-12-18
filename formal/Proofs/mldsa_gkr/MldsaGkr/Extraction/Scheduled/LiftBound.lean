import MldsaGkr.Extraction.Scheduled.Lift

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec Finset
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

def NoBadOKI (D : ExactDecoder) (n : ℕ) (dg : Digest) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∀ u seed tr s', extractorReplayI (depth n) dg π (lookH ℓ₀) (lookF ℓ₀) = some u →
    (Proof.Rom.innerSeed dg).run (lookH ℓ) (lookF ℓ) = some seed →
    replayU (lookF ℓ) (innerProgramCut n dg) (startState π seed) = some ((true, tr), s') →
    NoBadTrace D (codes (generated (depth n))) (rootWordsI (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u.roots)
      (innerKnown (depth n) u.known) tr 0

noncomputable def nbTargetsI {α : Type} (D : ExactDecoder) (p : ℕ) (dg : α → Digest) (π : α → Proof)
    (w : α × Log) (ℓ : Log) (i : ℕ) : Option GrindTarget :=
  (nbDataI p (dg w.1) (π w.1) w.2).bind fun d ↦ d.target p D (wordsOfI w.2 d.u) ℓ i

noncomputable def nbIndicesI {α : Type} (p : ℕ) (dg : α → Digest) (π : α → Proof) (w : α × Log) : Finset (ℕ) :=
  match nbDataI p (dg w.1) (π w.1) w.2 with
  | some _ => Finset.range (starts p).length
  | none => ∅

noncomputable def nbWeightsI {α : Type} (p : ℕ) (dg : α → Digest) (π : α → Proof) (w : α × Log) (i : ℕ) : ℝ≥0∞ :=
  match nbDataI p (dg w.1) (π w.1) w.2 with
  | some d => d.weight p i
  | none => 0

theorem targetI_spec {α : Type} {D : ExactDecoder} {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24)
    (hs : Checked p (generated p)) {dg : α → Digest} {π : α → Proof} {w : α × Log}
    {l : Log} {i : ℕ} {g : GrindTarget}
    (h : nbTargetsI D p dg π w l i = some g) :
    (∀ e, nbTargetsI D p dg π w (l ++ [e]) i = some g) ∧
    i ∈ nbIndicesI p dg π w ∧
    2⁻¹ ^ min g.bits 64 * g.bad.card * 2⁻¹ ^ 192 ≤ nbWeightsI p dg π w i := by
  unfold nbTargetsI at h ⊢
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [nbIndicesI, nbWeightsI, hd, Option.bind_some]
  have hst : d.start = startOnI (dg w.1) (π w.1) := by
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
      rw [innerSeed_run_append hseed, Option.map_some]
    rw [hs0', Option.bind_some]
    exact skTarget_mono (fun x v hx ↦ lookF_append_of_some hx _) h
  · obtain ⟨-, hopA⟩ := sk_opsI hq
    unfold skTarget at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hopA] at hop
    obtain rfl := Option.some.inj hop
    simp only [NBDataI.weight, hk, ↓reduceIte, opBits, Nat.zero_min, pow_zero, one_mul]
    gcongr
    exact_mod_cast card_badI_le lo hi hs hd D (wordsOfI w.2 d.u) i r.1

theorem prEvent_logged2_noBadOKI_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (D : ExactDecoder) (n : ℕ) (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) (dg : α → Digest) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail (Proof.Rom.innerSeeds n (depth n)) w.2.2 ∧ ¬ NoBadOKI D n (dg w.1.1) (π w.1.1) w.1.2 w.2.2)] ≤
      (WhirExt.liftErrorS (generated (depth n))) := by
  classical
  have hB : ∀ w₀, ∑ i ∈ nbIndicesI (depth n) dg π w₀, nbWeightsI (depth n) dg π w₀ i ≤ (WhirExt.liftErrorS (generated (depth n))) := by
    intro w₀
    rcases hd : nbDataI (depth n) (dg w₀.1) (π w₀.1) w₀.2 with _ | d
    · simp [nbIndicesI, hd]
    · simp only [nbIndicesI, nbWeightsI, hd]
      exact sum_weightI_le lo hi hs hd
  refine (prEvent_mono_of_support _ _ _ fun w _ h ↦ ?_).trans
    (prEvent_logged2_grindTargetsOn_le A V QV hV (nbIndicesI (depth n) dg π) (nbTargetsI D (depth n) dg π)
      (fun _ _ e _ _ _ h ↦ (targetI_spec lo hi hs h).1 e) (fun _ _ _ _ _ h ↦ (targetI_spec lo hi hs h).2.1)
      (nbWeightsI (depth n) dg π) (fun _ _ _ _ _ h ↦ (targetI_spec lo hi hs h).2.2) (WhirExt.liftErrorS (generated (depth n))) hB)
  rcases h with h | ⟨hf, hnb⟩
  · exact Or.inl h
  by_cases hpre : w.1.2 <+: w.2.2
  swap
  · exact Or.inl hpre
  right
  simp only [NoBadOKI, not_forall] at hnb
  obtain ⟨u, seed, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  obtain ⟨u', t, hu', -, ht, -⟩ := extractorReplayI_cut lo hi hs hpre hseed hrep
  rw [hx] at hu'
  cases hu'
  have hd : nbDataI (depth n) (dg w.1.1) (π w.1.1) w.1.2 =
      some ⟨startOnI (dg w.1.1) (π w.1.1), u, t⟩ := by
    simp only [nbDataI, Option.bind_some, hx, ht, Option.map_some]
  have hTd : nbTargetsI D (depth n) dg π w.1 = fun ℓ' i ↦
      (⟨startOnI (dg w.1.1) (π w.1.1), u, t⟩ : NBDataI).target (depth n) D (wordsOfI w.1.2 u) ℓ' i := by
    funext ℓ' i
    simp only [nbTargetsI, hd, Option.bind_some]
  rw [hTd]
  exact hitPast_of_not_noBadI D lo hi hs hf hpre hd hseed hrep hnb

end MldsaGkr.Extraction.Scheduled
