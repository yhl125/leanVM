import MldsaGkr.Verifier.ShapeGkr

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

def ResultShape (p : Nat) (k : KeccakResult) : Prop :=
  k.inst.length = p+7 ∧ k.out.length = 25

theorem shapeFit (p : Nat) : Fits (ResultShape p) (keccakOps p) (keccakFrag p) := keccakFit p

theorem shape_of_return {p h k} (hr : (keccakFrag p).after h = some (.ret k)) : ResultShape p k := by
  obtain ⟨_,_,hf⟩ := (shapeFit p).history hr
  cases hf
  assumption

end MldsaGkr.Proof.Keccak
