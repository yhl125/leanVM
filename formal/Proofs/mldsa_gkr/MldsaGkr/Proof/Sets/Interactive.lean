import MldsaGkr.Proof.Interactive

namespace MldsaGkr.Proof.Sets.Interactive

open LeanVM.Protocol.Compile
open MldsaGkr.Proof.Interactive

-- The strategy and its bound are polymorphic in the whole verifier program.
theorem certG_interactive_le {P : VerifierProgram Bool} {G : List Ev → Prop}
    (C : CertG P G) (S : MldsaGkr.Proof.Interactive.Strategy) {h p}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hd : C.D h) :
    accBad S G h p ≤ budget C h p :=
  MldsaGkr.Proof.Interactive.certG_interactive_le C S hr hb ha hd

end MldsaGkr.Proof.Sets.Interactive
