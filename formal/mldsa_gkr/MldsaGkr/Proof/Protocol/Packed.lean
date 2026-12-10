import MldsaGkr.Proof.Keccak.Linear
import MldsaGkr.Proof.Protocol.RowForms
import MldsaGkr.Reduction.ProductDescent
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction MldsaGkr.Bridge.PhysicalProducts
open MLDSA.Lemmas.ZEncoding LeanVM.Parameters LeanVM.Protocol.Verifier Finset
noncomputable section

/-- Disjoint fields in the emitted 64-bit word add without carrying into one another. -/
theorem packed_add {low k : Nat} (bound : low < 2^k) (hi : Nat) :
    eOfNat (low + 2^k*hi) = eOfNat low + eOfNat (2^k*hi) := by
  have split : low + 2^k*hi = low ^^^ (2^k*hi) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ bound,Nat.testBit_xor,Nat.testBit_two_pow_mul]
    by_cases lt : j < k
    · simp [lt,show ¬j ≥ k by lia]
    · simp [lt,Nat.le_of_not_gt lt,Nat.testBit_lt_two_pow
        (bound.trans_le (Nat.pow_le_pow_right (by decide) (by lia) : 2^k ≤ 2^j))]
  rw [split]
  change Keccak.embedLane (UInt64.ofNat (_ ^^^ _)) = _
  rw [UInt64.ofNat_xor,Keccak.embed_xor]
  rfl

theorem packed_bits (f : Nat → Bool) (width shift : Nat) :
    eOfNat (2^shift * bitValue f width) =
      ∑ j ∈ range width, eOfNat (2^(shift+j)) * FixedProjection.bitE (f j) := by
  induction width with
  | zero => change eOfNat (2^shift*0) = _; simp [show eOfNat 0 = 0 by rfl]
  | succ w ih =>
    rw [bitValue,Finset.sum_range_succ]
    cases e : f w
    · simp [FixedProjection.bitE,ih]
    · simp only [ite_true,Nat.mul_add,←Nat.pow_add,FixedProjection.bitE, mul_one]
      have small : 2^shift * bitValue f w < 2^(shift+w) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left (bitValue_lt ..) (Nat.two_pow_pos _)
      simpa only [Nat.mul_one,ih,FixedProjection.bitE] using packed_add small 1

theorem packed_encode (v r s k i : Nat) (hv : v < 2^23) (hr : r < 512)
    (hs : s < 16) (hk : k < 16) :
    MldsaGkr.Verifier.pinE_embed (encode v r s k i) = eOfNat v + eOfNat (2^23*r) +
      eOfNat (2^32*s) + eOfNat (2^36*k) + eOfNat (2^40*i) := by
  change eOfNat (v+2^23*r+2^32*s+2^36*k+2^40*i) = _
  rw [packed_add (k := 40) (by lia),packed_add (k := 36) (by lia),
    packed_add (k := 32) (by lia),packed_add hv]

end
end MldsaGkr.Proof.Protocol

