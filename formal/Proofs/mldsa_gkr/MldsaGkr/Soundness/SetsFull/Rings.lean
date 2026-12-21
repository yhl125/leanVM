import MldsaGkr.Soundness.SetsFull.Initial

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Proof.Protocol

theorem root_budget (p : Params) (hp : Wide p) {n : Nat}
    (ok : Verifier.Sets.validCount (variant p hp) n) :
    513 * Indexed.bound p hp n ≤ 2^64 :=
  (SetsRom.initial_bounds p hp ((Verifier.Sets.count_depth _ _).mp ok).2).2

alias ring_cap := Indexed.ring_cap
noncomputable abbrev ring_pair := @Indexed.ring_pair

end MldsaGkr.Soundness.SetsFull
