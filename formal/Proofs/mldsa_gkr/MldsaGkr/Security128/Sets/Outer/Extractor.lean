import MldsaGkr.Security128.Sets.Image
import MldsaGkr.Security128.Outer.Extractor
import LeanVM.Protocol.EndToEnd.Sound.Statements
import LeanVM.Protocol.Extraction.Sound

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Rom
open MldsaGkr.Security128.Outer MldsaGkr.Contraction.Sets

/-- Use exactly the replayed words and digest. The log conditions remain premises. -/
theorem extract_valid {im : Image} {a : Node} {prog : LeanIsaProgram} {input : PublicInput}
    (st : CommonStatement im a prog input) (D : ExactDecoder) {π : Proof} {ℓ₀ ℓ : Log}
    (hf : ¬ Fail Sound.leanVmSeeds ℓ) (pre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ)
      (leanVmSeed im.bytecode (publicDigest commonIV a.declared a.da a.deferred))
      (leanVmVerifierProgram im.bytecode (publicDigest commonIV a.declared a.da a.deferred)) π =
        some true)
    (good : Sound.stmtG openingIface prog input (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed im.bytecode (publicDigest commonIV a.declared a.da a.deferred))
      (leanVmVerifierProgram im.bytecode (publicDigest commonIV a.declared a.da a.deferred)) π))
    (lift : NoBadOK D im.bytecode (publicDigest commonIV a.declared a.da a.deferred) π ℓ₀ ℓ)
    (roots : ¬ Sound.RootsAnswered im.bytecode (publicDigest commonIV a.declared a.da a.deferred)
      π ℓ₀ ℓ) :
    ∃ t, extractAS D prog input (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀))
      (lookF ℓ₀) π = some t ∧ ValidExecution prog input t := by
  rw [← st.words,← st.digest] at hv good lift roots
  exact extractAS_valid D hf pre hv good lift roots
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover (Sound.keysCover_lookH ℓ₀)))

end MldsaGkr.Security128.Sets.Outer
