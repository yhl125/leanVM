import MldsaGkr.Extraction.Scheduled.Replay
import MldsaGkr.Extraction.Seed

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

def seedTargetI (p : ℕ) (dg : Digest) (π : Proof) (ℓ : Log) (i : ℕ) : Option KeccakState :=
  ((Proof.Rom.innerSeed dg).run (lookH ℓ) (lookF ℓ)).bind fun seed ↦
    ((grindsFrom 0 (skInner p))[i]?).bind fun g ↦
      (skelReplay (lookF ℓ) ((skInner p).take g.1) [] (startState π seed)).bind fun r ↦
        opChalIn (lookF ℓ) (.grind g.2) r.2

def grindBitsI (p i : ℕ) : ℕ := (((grindsFrom 0 (skInner p))[i]?).map (·.2)).getD 0

theorem seedTargetI_append {p : ℕ} {dg : Digest} {π : Proof} {ℓ : Log} {i : ℕ} {t : KeccakState}
    (h : seedTargetI p dg π ℓ i = some t) (e : Entry) : seedTargetI p dg π (ℓ ++ [e]) i = some t := by
  unfold seedTargetI at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hF : ∀ x v, lookF ℓ x = some v → lookF (ℓ ++ [e]) x = some v :=
    fun x v hx ↦ lookF_append_of_some hx _
  rw [innerSeed_run_append hseed, Option.bind_some, hg, Option.bind_some,
    skelReplay_mono hF hr, Option.bind_some]
  exact opChalIn_mono hF h

theorem seedTargetI_answered {p : ℕ} {dg : Digest} {π : Proof} {ℓ : Log} {i : ℕ} {t : KeccakState}
    (h : seedTargetI p dg π ℓ (i + 1) = some t) : TargetAnswered (seedTargetI p dg π) ℓ i := by
  unfold seedTargetI at h
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g', hg', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r', hr', -⟩ := Option.bind_eq_some_iff.mp h
  have hlt : i < (grindsFrom 0 (skInner p)).length := by
    have := (List.getElem?_eq_some_iff.mp hg').1
    lia
  have hg : (grindsFrom 0 (skInner p))[i]? = some (grindsFrom 0 (skInner p))[i] :=
    List.getElem?_eq_getElem hlt
  have hgg := grindsFrom_lt hg hg' (Nat.lt_succ_self i)
  obtain ⟨-, hop⟩ := grindsFrom_get hg
  rw [Nat.sub_zero] at hop
  obtain ⟨r₁, hr₁⟩ := skelReplay_take_of_le hr' (Nat.succ_le_of_lt hgg)
  rw [List.take_add_one, hop, Option.toList_some, skelReplay_append] at hr₁
  obtain ⟨⟨h₁, s₁⟩, h₁r, hr₁⟩ := Option.bind_eq_some_iff.mp hr₁
  obtain ⟨r₂, hr₂, -⟩ := Option.map_eq_some_iff.mp hr₁
  rw [skelReplay_cons] at hr₂
  obtain ⟨r₃, hst, -⟩ := Option.bind_eq_some_iff.mp hr₂
  obtain ⟨-, -, -, t₀, u, -, -, -, ht₀, hu, -⟩ := grind_step hst
  refine ⟨t₀, ?_, ?_⟩
  · unfold seedTargetI
    rw [hseed, Option.bind_some, hg, Option.bind_some, h₁r, Option.bind_some]
    exact ht₀
  · obtain ⟨j, hj, hej, -⟩ := (lookF_eq_some_iff _ _ _).mp hu
    exact mem_fIns_of_getElem hj hej

theorem grindSum_skInner {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) : 122 ≤ grindSum (skInner p) := by
  rw [skInner, grindSum_append, WhirExt.grindSum_opening]
  exact (WhirExt.levelsBits_ge lo hi).trans (Nat.le_add_left _ _)

theorem grindBitsI_sum {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) :
    122 ≤ ∑ i ∈ Finset.range (grindsFrom 0 (skInner p)).length, min (grindBitsI p i) 64 := by
  simp only [grindBitsI]
  rw [sum_range_getD, sum_grindsFrom]
  exact grindSum_skInner lo hi

theorem seedFresh_chainI {n : ℕ} (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) {dg : Digest} {π : Proof} {ℓ₀ ℓ : Log}
    (hf : ¬ Fail (Proof.Rom.innerSeeds n (depth n)) ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ) (Proof.Rom.innerSeed dg) (MldsaGkr.program n (generated (depth n)) dg) π = some true)
    (hs₀ : ((Proof.Rom.innerSeed dg).run (lookH ℓ₀) (lookF ℓ₀)).isSome = false) :
    ∀ i < (grindsFrom 0 (skInner (depth n))).length, ChainHit (seedTargetI (depth n) dg π)
      (fun _ i u ↦ powOk (grindBitsI (depth n) i) (Keccak.lane u 2) = true) ℓ₀.length ℓ i := by
  obtain ⟨seed, _, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨tr, hxg⟩ := xrun_innerProgramG hx
  obtain ⟨_, _, _, hrep, _⟩ := replayU_innerCut (F' := lookF ℓ) hi hxg
    ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  obtain ⟨hist, hafter, hsk⟩ := skelReplay_of_replayU (lookF ℓ) _ _ [] hrep
  have hfit := (skel_innerCut n lo hi hs dg).1 [] hist _ hafter
  have hsk' : skelReplay (lookF ℓ) (skInner (depth n)) [] (startState π seed) = some (hist, _) := hsk _ hfit
  have hpow := powOk_of_replayU _ _ _ _ _ hrep hfit hsk'
  obtain ⟨j₀, hj₀, hout, hseedk⟩ := seed_freshI hpre hseed hs₀
  intro i hi
  have hg : (grindsFrom 0 (skInner (depth n)))[i]? = some (grindsFrom 0 (skInner (depth n)))[i] :=
    List.getElem?_eq_getElem hi
  obtain ⟨-, hop⟩ := grindsFrom_get hg
  rw [Nat.sub_zero] at hop
  obtain ⟨j, t, u, h₁', s₁', hj, hjl, hej, hr', ht', hpw⟩ := hit_of_grind hf hsk' hout hpow hop
  refine ⟨j, by lia, hjl, t, u, hej, ?_, ?_⟩
  · unfold seedTargetI
    rw [hseedk j hj, Option.bind_some, hg, Option.bind_some, hr',
      Option.bind_some]
    exact ht'
  · simp only [grindBitsI, hg, Option.map_some, Option.getD_some]
    exact hpw

theorem prEvent_logged2_seedFreshI_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (n : ℕ) (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) (dg : α → Digest) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail (Proof.Rom.innerSeeds n (depth n)) w.2.2 ∧
        Rom.verify (lookH w.2.2) (lookF w.2.2) (Proof.Rom.innerSeed (dg w.1.1))
          (MldsaGkr.program n (generated (depth n)) (dg w.1.1)) (π w.1.1) = some true ∧
        ((Proof.Rom.innerSeed (dg w.1.1)).run (lookH w.1.2) (lookF w.1.2)).isSome = false)] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 122 := by
  have h0 : Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      HitPastG (fun (_ : Log) (_ _ : KeccakState) ↦ False) w.1.2.length w.2.2] ≤ 0 :=
    prEvent_logged2_targetsOn_le A V QV hV (fun _ ↦ (∅ : Finset Unit)) (fun _ _ _ ↦ none)
      (fun _ _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ ↦ False) (fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ by simp [ind]) 0 (fun _ ↦ by simp)
  -- The chain of the cut verifier's proofs of work.
  have h1 := prEvent_logged2_grindChain_le A V QV hV
    (fun _ ↦ True) (fun _ ↦ (grindsFrom 0 (skInner (depth n))).length)
    (fun w ↦ seedTargetI (depth n) (dg w.1) (π w.1)) (fun _ _ e _ _ _ h ↦ seedTargetI_append h e)
    (fun _ _ _ _ _ h ↦ seedTargetI_answered h) (fun _ i ↦ grindBitsI (depth n) i) 122
    (fun _ _ ↦ grindBitsI_sum lo hi)
  have h2 := (prEvent_or_le _ _ _).trans ((add_le_add h0 h1).trans_eq (zero_add _))
  refine (prEvent_mono _ _ _ ?_).trans h2
  rintro w (h | ⟨hf, hv, hs₀⟩)
  · exact Or.inl (Or.inl h)
  · by_cases hpre : w.1.2 <+: w.2.2
    · exact Or.inr ⟨trivial, seedFresh_chainI lo hi hs hf hpre hv hs₀⟩
    · exact Or.inl (Or.inl hpre)

end MldsaGkr.Extraction.Scheduled
