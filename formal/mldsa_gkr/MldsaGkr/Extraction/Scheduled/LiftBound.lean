import MldsaGkr.Extraction.Scheduled.Lift

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec Finset
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

def NoBadOKI (D : NearDecoder) (n : ℕ) (dg : Digest) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∀ u seed tr s', extractorReplayI (depth n) dg π (lookH ℓ₀) (lookF ℓ₀) = some u →
    (Proof.Rom.innerSeed dg).run (lookH ℓ) (lookF ℓ) = some seed →
    replayU (lookF ℓ) (innerProgramCut n dg) (startState π seed) = some ((true, tr), s') →
    NoBadTrace D (codes (generated (depth n))) (rootWordsI (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u.roots)
      (innerKnown (depth n) u.known) tr 0

noncomputable def nbTargetsI {α : Type} (D : NearDecoder) (p : ℕ) (dg : α → Digest) (π : α → Proof)
    (w : α × Log) (ℓ : Log) (i : ℕ × Bool) : Option GrindTarget :=
  (nbDataI p (dg w.1) (π w.1) w.2).bind fun d ↦ d.target p D (wordsOfI w.2 d.u) ℓ i

noncomputable def nbIndicesI {α : Type} (p : ℕ) (dg : α → Digest) (π : α → Proof) (w : α × Log) : Finset (ℕ × Bool) :=
  match nbDataI p (dg w.1) (π w.1) w.2 with
  | some _ => Finset.range (starts p).length ×ˢ Finset.univ
  | none => ∅

noncomputable def nbWeightsI {α : Type} (p : ℕ) (dg : α → Digest) (π : α → Proof) (w : α × Log) (i : ℕ × Bool) : ℝ≥0∞ :=
  match nbDataI p (dg w.1) (π w.1) w.2 with
  | some d => d.weight p i
  | none => 0

theorem prEvent_logged2_noBadOKI_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (D : NearDecoder) (n : ℕ) (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) (dg : α → Digest) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail (Proof.Rom.innerSeeds n (depth n)) w.2.2 ∧ ¬ NoBadOKI D n (dg w.1.1) (π w.1.1) w.1.2 w.2.2)] ≤
      (WhirExt.liftErrorS (generated (depth n))) := by
  classical
  have hT : ∀ w₀ ℓ e i g, w₀.2 <+: ℓ → nbTargetsI D (depth n) dg π w₀ ℓ i = some g →
      nbTargetsI D (depth n) dg π w₀ (ℓ ++ [e]) i = some g := by
    intro w₀ ℓ e i g _ h
    unfold nbTargetsI at h ⊢
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hd, Option.bind_some]
    obtain ⟨g', b⟩ := i
    cases b <;> simp only [NBDataI.target] at h ⊢ <;> split_ifs at h ⊢ <;>
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h <;> rw [hq, Option.bind_some] <;>
      exact skTarget_mono (fun x v hx ↦ lookF_append_of_some hx _) h
  have hJ : ∀ w₀ ℓ i g, w₀.2 <+: ℓ → nbTargetsI D (depth n) dg π w₀ ℓ i = some g →
      i ∈ nbIndicesI (depth n) dg π w₀ := by
    intro w₀ ℓ i g _ h
    unfold nbTargetsI at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbIndicesI, hd]
    obtain ⟨g', b⟩ := i
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩
    cases b <;> simp only [NBDataI.target] at h <;> split_ifs at h <;>
      obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp h <;>
      exact (List.getElem?_eq_some_iff.mp hq).1
  have hε : ∀ w₀ ℓ i g, w₀.2 <+: ℓ → nbTargetsI D (depth n) dg π w₀ ℓ i = some g →
      2⁻¹ ^ min g.bits 64 * g.bad.card * 2⁻¹ ^ 128 ≤ nbWeightsI (depth n) dg π w₀ i := by
    intro w₀ ℓ i g _ h
    unfold nbTargetsI at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbWeightsI, hd]
    obtain ⟨g', b⟩ := i
    cases b <;> simp only [NBDataI.target] at h <;> split_ifs at h with hk <;>
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h <;>
      obtain ⟨⟨hopG, -, hopB⟩, hcard⟩ := And.intro (sk_opsI hq)
        (card_badI_le lo hi hs hd D (wordsOfI w₀.2 d.u) g' q) <;>
      unfold skTarget at h <;>
      obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h <;>
      obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h <;>
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
    · rw [hopG] at hop
      obtain rfl := Option.some.inj hop
      simp only [NBDataI.weight, hk, ↓reduceIte, opBits, Whir.foldGrindingBits]
      rw [show min 7 64 = 7 from rfl]
      gcongr
      exact_mod_cast (hcard r.1).1
    · rw [hopB] at hop
      obtain rfl := Option.some.inj hop
      simp only [NBDataI.weight, hk, ↓reduceIte, opBits, Nat.zero_min, pow_zero, one_mul]
      gcongr
      rw [← hk]
      exact_mod_cast (hcard r.1).2
  have hB : ∀ w₀, ∑ i ∈ nbIndicesI (depth n) dg π w₀, nbWeightsI (depth n) dg π w₀ i ≤ (WhirExt.liftErrorS (generated (depth n))) := by
    intro w₀
    rcases hd : nbDataI (depth n) (dg w₀.1) (π w₀.1) w₀.2 with _ | d
    · simp [nbIndicesI, hd]
    · simp only [nbIndicesI, nbWeightsI, hd]
      exact sum_weightI_le lo hi hs hd
  refine (prEvent_mono_of_support _ _ _ fun w _ h ↦ ?_).trans
    (prEvent_logged2_grindTargetsOn_le A V QV hV (nbIndicesI (depth n) dg π) (nbTargetsI D (depth n) dg π) hT hJ
      (nbWeightsI (depth n) dg π) hε (WhirExt.liftErrorS (generated (depth n))) hB)
  rcases h with h | ⟨hf, hnb⟩
  · exact Or.inl h
  by_cases hpre : w.1.2 <+: w.2.2
  swap
  · exact Or.inl hpre
  right
  simp only [NoBadOKI, not_forall] at hnb
  obtain ⟨u, seed, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  have hF : ∀ x v, lookF w.1.2 x = some v → lookF w.2.2 x = some v := by
    obtain ⟨ℓ₁, h⟩ := hpre
    rw [← h]
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  unfold extractorReplayI at hx
  obtain ⟨seed₀, hseed₀, hx⟩ := Option.bind_eq_some_iff.mp hx
  have hss : seed₀ = seed := by
    obtain ⟨ℓ₁, h⟩ := hpre
    rw [← h, innerSeed_run_append hseed₀ ℓ₁] at hseed
    exact Option.some.inj hseed
  subst hss
  obtain ⟨u', t, hu', -, ht, -⟩ := replayUpToI_cut hF lo hi hs hrep
  rw [hx] at hu'
  cases hu'
  have hd : nbDataI (depth n) (dg w.1.1) (π w.1.1) w.1.2 =
      some ⟨startState (π w.1.1) seed₀, u, t⟩ := by
    simp only [nbDataI, hseed₀, Option.bind_some, hx, ht, Option.map_some]
  have hTd : nbTargetsI D (depth n) dg π w.1 = fun ℓ' i ↦
      (⟨startState (π w.1.1) seed₀, u, t⟩ : NBDataI).target (depth n) D (wordsOfI w.1.2 u) ℓ' i := by
    funext ℓ' i
    simp only [nbTargetsI, hd, Option.bind_some]
  rw [hTd]
  exact hitPast_of_not_noBadI D lo hi hs hf hpre hd hseed hrep hnb

end MldsaGkr.Extraction.Scheduled
