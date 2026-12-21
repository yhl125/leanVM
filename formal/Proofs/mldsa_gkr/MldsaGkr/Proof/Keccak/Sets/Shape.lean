import MldsaGkr.Proof.Sets.Verify
import MldsaGkr.Verifier.Sets.ShapeFront

namespace MldsaGkr.Proof.Keccak.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open Verifier.Sets
open LeanVM.Protocol.Compile

variable (p : Params) (hp : Wide p) (d : Nat)

def ResultShape (k : Verifier.KeccakResult) : Prop :=
  k.inst.length = laneHeight (variant p hp) d ∧ k.out.length = 25

theorem shapeFit : Verifier.Fits (ResultShape p hp d) (keccakOps (variant p hp) d)
    (keccakFrag (variant p hp) d) :=
  keccakFit _ _

theorem shape_of_return {h k}
    (hr : (keccakFrag (variant p hp) d).after h = some (.ret k)) : ResultShape p hp d k := by
  obtain ⟨_,_,hf⟩ := (shapeFit p hp d).history hr
  cases hf
  assumption

end MldsaGkr.Proof.Keccak.Sets
