import MldsaGkr.LeafFamily.Sets.Intervals
import MldsaGkr.LeafFamily.Padding

namespace MldsaGkr.LeafFamily.Sets
open LeanVM.Parameters
open LeanVM.Protocol.Verifier (eOfNat)

/-- mldsa_pad descends from the high bit of n−1. The state stores greater and equal. -/
def scan (tp bits : Nat → E) : Nat → Nat → E × E
  | 0, _ => (0,1)
  | k+1, i =>
    let (gt,eq) := scan tp bits k (i+1)
    (gt + eq * (1 + bits i) * tp i, eq * (1 + tp i + bits i))

theorem scan_vertex (x y k i : Nat) (hx : x < 2^(i+k)) (hy : y < 2^(i+k)) :
    scan (bitPoint x) (bitPoint y) k i =
      (if y / 2^i < x / 2^i then 1 else 0, if y / 2^i = x / 2^i then 1 else 0) := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hx hy
    simp [scan, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
  | succ k ih =>
    rw [scan, ih (i+1) (by rwa [show i+1+k = i+k.succ by omega])
      (by rwa [show i+1+k = i+k.succ by omega])]
    delta bitPoint
    simp only [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq]
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

theorem guest_padding (p n : Nat) (hn : 1 ≤ n) (cap : n ≤ 2^p) (x : BitVec p) :
    (scan (bitPoint x.toNat) (bitPoint (n-1)) p 0).1 =
      padSum p n (2^p) (bitPoint x.toNat) := by
  rw [scan_vertex _ _ _ _ (by simpa using x.isLt) (by rw [Nat.zero_add]; omega),
    padding_indicator p n cap x]
  simp only [pow_zero, Nat.div_one, show (n-1 < x.toNat) ↔ (n ≤ x.toNat) by omega]

theorem tag_padding_iff (p n : Nat) (hn : 1 ≤ n) (cap : n ≤ 2^p) (x : BitVec p) (idx : E) :
    eOfNat 0x722f6661 + idx + eOfNat 0x02000000 *
      (scan (bitPoint x.toNat) (bitPoint (n-1)) p 0).1 = eOfNat 0x702f6661 + idx ↔
      n ≤ x.toNat := by
  rw [guest_padding p n hn cap]
  exact LeafFamily.tag_padding_iff p n cap x idx

end MldsaGkr.LeafFamily.Sets
