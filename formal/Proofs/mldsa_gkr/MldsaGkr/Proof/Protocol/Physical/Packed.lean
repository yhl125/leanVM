import MldsaGkr.Proof.Protocol.Packed
import MldsaGkr.Bridge.Sets.Products

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide key kindShift)
open Bridge.Sets (Token encode)
open MldsaGkr.Verifier (pinE_embed)
open LeanVM.Parameters LeanVM.Protocol.Verifier

theorem packed_encode (p : Params) (hp : Wide p) {P : Nat} (x : Token p P) :
    pinE_embed (encode x) = eOfNat x.val + eOfNat (2^23*x.ordinal.val) +
      eOfNat (2^32*x.channel.val) + eOfNat (2^kindShift p*x.kind.val) + eOfNat (2^40*x.pos.val) := by
  have hv := x.val.isLt
  have hr := x.ordinal.isLt
  have hk := x.kind.isLt
  have hs := x.channel.isLt
  change eOfNat (key p x.val x.ordinal x.channel x.kind x.pos) = _
  delta key
  rcases hp with rfl|rfl
  · change x.channel.val < 30 at hs
    rw [show kindShift MLDSA.Spec.p65 = 37 from rfl, packed_add (k := 40) (by omega),
      packed_add (k := 37) (by omega),packed_add (k := 32) (by omega),packed_add hv]
  · change x.channel.val < 56 at hs
    rw [show kindShift MLDSA.Spec.p87 = 38 from rfl, packed_add (k := 40) (by omega),
      packed_add (k := 38) (by omega),packed_add (k := 32) (by omega),packed_add hv]

end MldsaGkr.Proof.Protocol.Physical
