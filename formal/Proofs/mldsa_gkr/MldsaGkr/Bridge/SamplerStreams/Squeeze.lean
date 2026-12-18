import MldsaGkr.Bridge.SignatureHash.Sponge

namespace MldsaGkr.Bridge.SamplerStreams
open MLDSA.Spec SignatureHash

def blockState (first : KeccakState) : Nat → KeccakState
  | 0 => first
  | k+1 => keccakF1600 (blockState first k)

/-- ML-DSA specification advances the permutation just before reading byte zero of the next block. -/
theorem squeeze_byte (first : KeccakState) (rate len t : Nat) (hr : rate = 168 ∨ rate = 136)
    (ht : t < len) :
    ((ShakeStream.squeeze ⟨first,rate,0⟩ len).1)[t]! =
      laneByte (blockState first (t/rate)) (t%rate) := by
  let byte k := laneByte (blockState first (k/rate)) (k%rate)
  let after : Nat → ShakeStream
    | 0 => ⟨first,rate,0⟩
    | k+1 => ⟨blockState first (k/rate), rate, k%rate+1⟩
  have next (k) : (after k).next = (byte k, after (k+1)) := by
    cases k with
    | zero => simp [after, byte, ShakeStream.next, blockState, laneByte, show 0 ≠ rate by lia]
    | succ k =>
      by_cases endBlock : k%rate+1 = rate
      · have d : (k+1)/rate = k/rate+1 := by rcases hr with rfl|rfl <;> lia
        have m : (k+1)%rate = 0 := by rcases hr with rfl|rfl <;> lia
        simp [after, ShakeStream.next, endBlock, byte, d, m, blockState, laneByte]
      · have d : (k+1)/rate = k/rate := by rcases hr with rfl|rfl <;> lia
        have m : (k+1)%rate = k%rate+1 := by rcases hr with rfl|rfl <;> lia
        simp [after, ShakeStream.next, endBlock, byte, d, m, laneByte]
  have bytes : (ShakeStream.squeeze ⟨first,rate,0⟩ len).1 = output byte len :=
    squeeze_output after byte len (fun k _ => next k)
  rw [bytes, getElem!_pos _ _ (by simpa [output, ByteArray.size] using ht)]
  exact Array.getElem_ofFn ..

end MldsaGkr.Bridge.SamplerStreams
