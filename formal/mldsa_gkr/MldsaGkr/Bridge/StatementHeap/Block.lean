import MldsaGkr.Bridge.StatementLeaf.Words

namespace MldsaGkr.Bridge.StatementHeap
open StatementTree MldsaGkr.PermutationSpec.Semantics

def byteLE (w : UInt64) (j : Nat) := (w >>> (8*j).toUInt64).toUInt8

def digestBytes (w : Nat → UInt64) : Digest :=
  Vector.ofFn fun i => byteLE (w (i.val/8)) (i.val%8)

def packLE (b : Nat → UInt8) : UInt64 :=
  (List.range 8).foldl (fun w j => w ||| ((b j).toUInt64 <<< (8*j).toUInt64)) 0

theorem byte_pack (b : Nat → UInt8) (j : Nat) (hj : j < 8) : byteLE (packLE b) j = b j := by
  let add (a : UInt64) (k : Nat) := a ||| ((b k).toUInt64 <<< (8*k).toUInt64)
  change byteLE (add (add (add (add (add (add (add (add 0 0) 1) 2) 3) 4) 5) 6) 7) j = b j
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  interval_cases j <;> interval_cases z <;>
    simp [byteLE, add, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

/-- Absorb the unique rate block of a short message and squeeze its first four lanes. -/
theorem one_block (m : Wire) (s : KeccakState) (hm : m.size < 135)
    (data : ∀ l < 17, ∀ j < 8, byteLE s[l]! j =
      if 8*l+j < m.size then m[8*l+j]! else if 8*l+j = m.size then 1
      else if 8*l+j = 135 then 128 else 0)
    (cap : ∀ l, 17 ≤ l → l < 25 → s[l]! = 0) :
    keccak256 m = digestBytes (fun l => (keccakF1600 s)[l]!) := by
  have size : (StatementLeaf.pad m).size = 136 := by
    simp [StatementLeaf.pad, Nat.mod_eq_of_lt (show m.size < 136 by lia)]
    lia
  have first : StatementLeaf.absorb (StatementLeaf.pad m) (Vector.replicate 25 0) 0 = s := by
    apply Vector.ext
    intro l hl
    rw [StatementLeaf.absorb_lane _ _ _ ⟨l,hl⟩, Vector.getElem_replicate, UInt64.zero_xor]
    split
    · rename_i h
      refine Eq.trans (StatementLeaf.pack_congr (g := StatementLeaf.octet s[l]) ?_)
        (StatementLeaf.pack_octets _)
      intro j hj
      rw [Nat.mul_zero, Nat.zero_add, StatementLeaf.pad_byte m size (by lia) (8*l+j) (by lia)]
      rw [← data l h j hj, getElem!_pos s l hl]
      interval_cases j <;> apply UInt8.toBitVec_inj.mp <;> rfl
    · simpa [getElem!_pos s l hl] using (cap l (by lia) hl).symm
  rw [StatementLeaf.keccak_eq, size]
  simp only [StatementLeaf.run, Nat.reduceDiv, List.range_one, List.foldl_cons, List.foldl_nil,
    first]
  rfl

end MldsaGkr.Bridge.StatementHeap
