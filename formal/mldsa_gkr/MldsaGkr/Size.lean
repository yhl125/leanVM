import MldsaGkr.Commitments
import MldsaGkr.Bridge.StatementTree.Tree

namespace MldsaGkr
open LeanVM.Protocol.Compile VerifierProgram

theorem depth_le_iff (n k : Nat) : depth n ≤ k ↔ 4 ≤ k ∧ n ≤ 2^k := by
  have size := MldsaGkr.Bridge.StatementTree.Shape.pow_depth ⟨n⟩
  change 2^(depth n) = max 16 n.nextPowerOfTwo at size
  constructor
  · intro le
    refine ⟨(depth_ge n).trans le,?_⟩
    exact (Nat.le_nextPowerOfTwo n).trans ((Nat.le_max_right ..).trans
      (size ▸ Nat.pow_le_pow_right (by decide : 0<2) le))
  · rintro ⟨hk,hn⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [size]
    exact Nat.max_le.mpr ⟨Nat.pow_le_pow_right (by decide : 0<2) hk,Nat.nextPowerOfTwo_le hn ⟨k,rfl⟩⟩

theorem tag_iff_count (n : Nat) : 40 + depth n ≤ 64 ↔ n ≤ 2^24 := by
  rw [show 40+depth n ≤64 ↔ depth n ≤24 by lia,depth_le_iff]
  simp


theorem sizeGuard_iff (n : Nat) : validCount n ↔ 1 ≤ n ∧ n ≤ 2^24 :=
  and_congr_right fun _ => tag_iff_count n

theorem reject_size {α : Type} {n : Nat} (h : n = 0 ∨ 2^24 < n) (rest : Unit → VerifierProgram α) :
    (require (validCount n)).bind rest = .fail := by
  have invalid : ¬ validCount n := by rw [sizeGuard_iff]; rcases h with rfl | h <;> lia
  simp [require, invalid, VerifierProgram.bind]

end MldsaGkr
