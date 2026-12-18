import MldsaGkr.Bridge.SignatureHash.Blocks

namespace MldsaGkr.Bridge.SignatureHash
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Rows

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

private def inputBits : KeccakBits := fun t l z => bit (stateAt stack i t 0)[l]! z
private def outputBits : KeccakBits := fun t l z => bit (outAt stack i t)[l]! z

private theorem absorbed_block (wire : ChallengeWiring stack i) (b : Fin 7)
    (l : Fin 17) (z : Fin 64) :
    absorbed (inputBits stack i) (outputBits stack i) b.val l.val z.val =
      bit (challengeBlock stack i b.val l.val) z := by
  let lane : Fin 25 := ⟨l.val, by lia⟩
  rcases b with ⟨b,hb⟩
  cases b with
  | zero =>
    have eq := wire.head lane
    change bit (stateAt stack i (slot 11) 0)[l.val]! z = _
    rw [getElem!_pos (stateAt stack i (slot 11) 0) l.val lane.isLt, eq]
  | succ b =>
    have eq := wire.continuation b hb lane
    simp only [absorbed, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, inputBits,
      outputBits, getElem!_pos (stateAt stack i _ 0) l.val lane.isLt,
      getElem!_pos (outAt stack i _) l.val lane.isLt]
    change (bit (stateAt stack i (slot (11+(b+1))) 0)[lane.val] z).xor
      (bit (outAt stack i (slot (11+b)))[lane.val] z) = _
    rw [eq]
    simp [bit, UInt64.toNat_xor, Nat.testBit_xor, lane]

private theorem block_w1 (b : Fin 7) (l : Fin 17) (w : Nat)
    (hw : w1Lane b.val l.val = some w) :
    challengeBlock stack i b.val l.val = rawWord stack i 1318912 w := by
  have addr : 8 ≤ 17*b.val+l.val ∧ 17*b.val+l.val < 104 ∧ 17*b.val+l.val-8 = w := by
    unfold w1Lane at hw
    split_ifs at hw <;> simp_all only [Option.some.injEq, reduceCtorEq] <;> lia
  simp [challengeBlock, Nat.not_le.mpr l.isLt, Nat.not_lt.mpr addr.1, addr.2.1, addr.2.2]

theorem w1_eq (wire : ChallengeWiring stack i) (highBits : HighBits stack i) :
    w1Bytes stack i = w1Encode (rdCoefficients (rdDigits (rdRows stack i))) := by
  let input := inputBits stack i
  let output := outputBits stack i
  have hw : W1LWiring (rdRows stack i) (rawBit stack i 1318912) input output := by
    refine ⟨highBits, ?_⟩
    intro b l z w h
    rw [absorbed_block stack i wire, block_w1 stack i b l w h]
    simp [rawBit, show (64*w+z.val)/64 = w by lia, show (64*w+z.val)%64 = z.val by lia]
  rw [← w1_wiring _ _ _ _ hw]
  apply bytesToBits_injective (by simp [w1Bytes, absorbedW1Bytes])
  intro t ht
  have bound : t < 6144 := by simpa [w1Bytes] using ht
  let b : Fin 7 := ⟨(512+t)/1088, by lia⟩
  let l : Fin 17 := ⟨(512+t)%1088/64, by lia⟩
  let z : Fin 64 := ⟨(512+t)%64, by lia⟩
  have addr : w1Lane b.val l.val = some (t/64) := by
    simp only [b,l,w1Lane]; split_ifs <;> (try congr 1) <;> lia
  rw [w1Bytes, absorbedW1Bytes, bytesFromBits_bits _ _ _ bound, bytesFromBits_bits _ _ _ bound,
    hw.2 b l z (t/64) addr, show 64*(t/64)+z.val = t by dsimp [z]; lia]

end MldsaGkr.Bridge.SignatureHash
