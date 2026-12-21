import MldsaGkr.Security128.Sets.Outer.Extractor
import MldsaGkr.Security128.Sets.Outer.Ladder
import MldsaGkr.Security128.Outer.Targets

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Sound
open MldsaGkr.Security128.Outer MldsaGkr.Contraction.Sets
open scoped ENNReal

theorem targets {im : Image} {a : Node} {prog : LeanIsaProgram} {input : PublicInput}
    (st : CommonStatement im a prog input) {π : Proof} {ℓ₀ : Log} {d : Sound.NBData}
    (hd : Sound.nbData im.bytecode (publicDigest commonIV a.declared a.da a.deferred) π ℓ₀ = some d)
    (D : ExactDecoder) :
    Sound.nbData (bytecodeWords prog) (publicInputDigest input) π ℓ₀ = some d ∧
    CertifiedShape d.u.sizes.1.stackLog d.u.sizes.2 ∧
    d.config.length = (certsOf d.u.sizes.1.stackLog d.u.sizes.2).length ∧
    Sound.TraceShape (targetCodes d) d.config.length d.t 0 ∧
    (Sound.traceRounds d.t).length = d.starts.length ∧
    (∀ cs g h, (badAlpha d D cs g h).card ≤ roundLimit d g) ∧
    ∑ g ∈ Finset.range d.starts.length, roundWeight d g ≤ Sound.liftError := by
  obtain ⟨adm,len,shape,rounds⟩ := nbData_shape hd
  exact ⟨by rw [st.words,st.digest,hd],ladder adm,len,shape,rounds,
    card_bad_le hd D,sum_weight_le hd⟩

end MldsaGkr.Security128.Sets.Outer
