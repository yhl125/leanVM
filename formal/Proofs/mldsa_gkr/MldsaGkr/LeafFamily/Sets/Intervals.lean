import MldsaGkr.LeafFamily.Intervals
import MldsaGkr.Contraction.Sets.Basis
import MldsaGkr.Verifier.Sets.Parsing

namespace MldsaGkr.LeafFamily.Sets
open Contraction.Sets

def paddingRecord : Lane → List UInt8
  | .ml44 => Verifier.Data.paddingRecord
  | .wide v => Verifier.Sets.Data.paddingRecord v

def recordSize : Lane → Nat
  | .ml44 => 1376
  | .wide v => Verifier.Sets.recordSize v

def keySize : Lane → Nat
  | .ml44 => 1312
  | .wide v => (Verifier.Sets.params v).pkBytes

set_option maxRecDepth 12000 in
theorem padded_width (l : Lane) : (paddingRecord l).length = recordSize l := by
  cases l with
  | ml44 => decide +kernel
  | wide v =>
    change (Verifier.Sets.Data.paddingRecord v).length = Verifier.Sets.recordSize v
    delta Verifier.Sets.Data.paddingRecord
    exact Vector.length_toList

theorem suffix (n i : Nat) (h : i < 2^depth n) :
    (∃ b ∈ intervals n (2^depth n), b.base ≤ i ∧ i < b.stop) ↔ n ≤ i :=
  (intervals_cover ..).trans (and_iff_left h)

theorem partition (n : Nat) : n + (2^depth n - n) = 2^depth n :=
  Nat.add_sub_of_le (Bridge.Sets.count_le n)

end MldsaGkr.LeafFamily.Sets
