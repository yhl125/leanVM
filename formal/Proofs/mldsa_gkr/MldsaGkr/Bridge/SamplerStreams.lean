import MldsaGkr.Bridge.SamplerStreams.Heads
import MldsaGkr.Bridge.SamplerStreams.Squeeze

namespace MldsaGkr.Bridge.SamplerStreams
open MLDSA.Spec SignatureHash Permutation MldsaGkr.PermutationSpec.Protocol.KeccakGkr

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

/-- Pointwise equations on the packed words of one squeeze chain. -/
structure Wiring (start count e : Nat) (headLane : Nat → UInt64) : Prop where
  head : ∀ l : Fin 25, (stateAt stack i start 0)[l.val] = headLane l.val
  mid : ∀ b < count, stateAt stack i (start+b) 1 = roundsFrom 0 12 (stateAt stack i (start+b) 0)
  continuation : ∀ b, b+1 < count → outAt stack i (start+b) = stateAt stack i (start+(b+1)) 0
  term : outAt stack i (start+(count-1)) = terminal stack i e

abbrev MatrixWiring (r j : Fin 4) := Wiring stack i (8*(4*r.val+j.val)) 6 (4*r.val+j.val)
  (headLane stack i .pk (matrixTag (4*r.val+j.val)) 20)

abbrev BallWiring := Wiring stack i 78 2 19 (headLane stack i .sig 31 16)

def rateState (start count e b : Nat) :=
  if b+1 < count then stateAt stack i (start+(b+1)) 0 else terminal stack i e

private theorem rateState_eq {start count e : Nat} {head : Nat → UInt64}
    (wire : Wiring stack i start count e head) (b : Nat) (hb : b < count) :
    rateState stack i start count e b =
      blockState (keccakF1600 (stateAt stack i start 0)) b := by
  have perm (k : Nat) (hk : k < count) : outAt stack i (start+k) =
      keccakF1600 (stateAt stack i (start+k) 0) :=
    permutation_eq_firstFamily _ i _ _ (wire.mid k hk) rfl
  have output (k : Nat) (hk : k < count) : outAt stack i (start+k) =
      blockState (keccakF1600 (stateAt stack i start 0)) k := by
    induction k with
    | zero => simpa [blockState] using perm 0 hk
    | succ k ih =>
      rw [perm _ hk, ← wire.continuation k hk, ih (by lia), blockState]
  rw [← output b hb, rateState]
  split
  · exact (wire.continuation b ‹_›).symm
  · rw [show b = count-1 by lia, wire.term]

/-- XS reads the next input in the first five blocks and the matrix terminal in block five. -/
theorem matrix_stream (r j : Fin 4) (wire : MatrixWiring stack i r j) (t : Fin 1008) :
    let σ := 4*r.val+j.val
    laneByte (rateState stack i (8*σ) 6 σ (t.val/168)) (t.val%168) =
      (SHAKE128 (seed stack i .pk ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1) 1008)[t.val]! := by
  dsimp only
  rw [rateState_eq stack i wire _ (by lia), SHAKE128, SHAKE128Bits,
    matrix_init stack i r j _ wire.head, squeeze_byte _ _ _ _ (Or.inl rfl) t.isLt]

/-- SignBit takes the first eight bytes from IN(79). ChallengeByte reads the following 264 bytes. -/
theorem ball_stream (wire : BallWiring stack i) :
    let xof := SHAKE256 (seed stack i .sig) 272
    (∀ s : Fin 8, laneByte (stateAt stack i 79 0) s.val = xof[s.val]!) ∧
    (∀ u : Fin 264, (if u.val < 128 then laneByte (stateAt stack i 79 0) (8+u.val)
      else laneByte (terminal stack i 19) (u.val-128)) = xof[8+u.val]!) := by
  have byte (t : Nat) (ht : t < 272) :
      laneByte (rateState stack i 78 2 19 (t/136)) (t%136) =
        (SHAKE256 (seed stack i .sig) 272)[t]! := by
    rw [rateState_eq stack i wire _ (by lia), SHAKE256, SHAKE256Bits,
      ball_init stack i _ wire.head, squeeze_byte _ _ _ _ (Or.inr rfl) ht]
  constructor
  · intro s
    simpa [rateState, Nat.div_eq_of_lt (by lia : s.val < 136),
      Nat.mod_eq_of_lt (by lia : s.val < 136)] using byte s.val (by lia)
  · intro u
    by_cases h : u.val < 128
    · simpa [rateState, h, Nat.div_eq_of_lt (by lia : 8+u.val < 136),
        Nat.mod_eq_of_lt (by lia : 8+u.val < 136)] using byte (8+u.val) (by lia)
    · simpa [rateState, h, show (8+u.val)/136 = 1 by lia,
        show (8+u.val)%136 = u.val-128 by lia] using byte (8+u.val) (by lia)

end MldsaGkr.Bridge.SamplerStreams
