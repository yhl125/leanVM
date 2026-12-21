import MldsaGkr.Proof.Protocol.Indexed.PrefixPrice

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Proof.Protocol

noncomputable abbrev initial := Indexed.initial
noncomputable abbrev initialSpec := @Indexed.initialSpec
noncomputable abbrev initialOod := @Indexed.initialOod

theorem initialOodBudget (p : Params) (hp : Wide p) {n : Nat}
    (ok : Verifier.Sets.validCount (variant p hp) n) :
    pairs (Indexed.bound p hp n) * (17+depth n) ≤ 2^64 :=
  (SetsRom.initial_bounds p hp ((Verifier.Sets.count_depth _ _).mp ok).2).1

end MldsaGkr.Soundness.SetsFull
