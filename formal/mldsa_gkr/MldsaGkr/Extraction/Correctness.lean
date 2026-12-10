import MldsaGkr.Extraction.Scheduled.Correctness
import MldsaGkr.Soundness.EveryN
import LeanVM.Protocol.Extraction.Sound

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

theorem inner_partI_logged2 {n : ℕ} (tag : validCount n)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ)
    (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (MldsaGkr.familyVerifier n (generated (depth n)))}[
      acceptAndBadAt n (generated (depth n)) (TraceGood n (generated (depth n)))
      ((w.1.1, w.2.1), w.2.2)] ≤
      ((Q + QV (generated (depth n)) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ ^ 125 + ((5 * (Q + QV (generated (depth n))) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have full := rom_full_log_every_n n tag.1 A Q hA (TraceGood n (scheduleFor n)) List.mem_cons_self
  have margin := sharp_margin_every_n n tag.1
  dsimp only at full margin
  simp only [scheduleFor, tagBound, ite_eq_left tag.2] at full margin
  rw [PrFullLog, logExperiment_eq_logged2, prEvent_map] at full
  apply full.trans
  simp only [fullLogBound, Nat.cast_mul, Nat.cast_ofNat]
  gcongr

theorem innerExtract_logged2 (D : NearDecoder) (n : ℕ) (tag : validCount n)
    (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (MldsaGkr.familyVerifier n (scheduleFor n))}[w.2.1 = true ∧
      ¬ GoodOut n w.1.1.1 (extractIn D (depth n) w.1.1.1 (lookH w.1.2)
        (Extraction.supportKeys (lookH w.1.2)) (lookF w.1.2) w.1.1.2)] ≤ epsRomIn n Q := by
  rw [scheduleFor, ite_eq_left tag.2]
  let V := MldsaGkr.familyVerifier n (generated (depth n))
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; lia
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  have hV := queryBound n _ hs
  have h₁ := inner_partI_logged2 tag A Q hA
  have h₂ := prEvent_logged2_noBadOKI_le A V _ hV D n lo hi hs Prod.fst Prod.snd
  have h₃ := prEvent_logged2_rootsI_le A V _ hV (depth n) Prod.fst Prod.snd
  have h₄ := prEvent_logged2_seedFreshI_le A V _ hV n lo hi hs Prod.fst Prod.snd
  apply (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add h₁
      ((prEvent_or_le _ _ _).trans (add_le_add h₂ h₄)))) h₃))
  rintro w ⟨accepted, bad⟩
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨⟨hfull, ⟨hprefix, noLift⟩, _, noSeed⟩, _, roots⟩ := hn
  have good := not_or.mp (fun h ↦ hfull ⟨accepted, h⟩)
  have hf := good.1
  have replay := not_ne_iff.mp (not_or.mp good.2).1
  have run := not_not.mp (not_or.mp good.2).2
  have hs : ((Proof.Rom.innerSeed w.1.1.1).run (lookH w.1.2) (lookF w.1.2)).isSome := by
    by_contra miss
    exact noSeed ⟨hf, replay, by simpa using miss⟩
  have nb := Classical.byContradiction fun h ↦ noLift ⟨hf,h⟩
  exact bad (extractIn_valid D tag hf (not_not.mp hprefix) replay run hs nb roots
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH _))))

end MldsaGkr.Extraction.Scheduled

-- FixedTable also uses this equation. Keep its original module of first generation.
attribute [local simp] MldsaGkr.Verifier.badQ.eq_1
