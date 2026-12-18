import MldsaGkr.Bridge.MatrixRows.Rows
import MldsaGkr.Bridge.SamplerStreams

namespace MldsaGkr.Bridge.BallChoices
open MldsaGkr.Rows MldsaGkr.Rows.Gates MLDSA.Lemmas.ZEncoding SignatureHash

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

def scCol (u b : Nat) := rawBit stack i (1762304 + 512*b) u
def sjCol (t b : Nat) := rawBit stack i (2752896 + 64*b) t
def sjIndex (t : Nat) := bitValue (sjCol stack i t) 8
def sjSign (t : Nat) : Int := if sjCol stack i t 8 then -1 else 1

def indexByte (c : Nat → Bool) := bitValue c 8
def counter (c : Nat → Bool) := bitValue (fun b => c (8+b)) 6
def portSampleChallenge (c : Nat → Bool) (name : String) := port name ((SampleChallenge c).read c 14).2
def eligible (n y : Nat) := decide (n < 39 ∧ y ≤ 217+n)

structure RowWiring : Prop where
  accept : ∀ u < 512, let c := scCol stack i u
    (SampleChallenge c).accepts (wires c 14 27) (fun _ => True)
  seed : wires (scCol stack i 0) 8 6 = bits 0 6
  copy : ∀ u < 511, wires (scCol stack i (u+1)) 8 6 = portSampleChallenge (scCol stack i u) "nxt"

theorem eff_column (c : Nat → Bool) : portSampleChallenge c "eff" = [c 34] := by cbv

theorem sc_ports (c : Nat → Bool) (accepted : (SampleChallenge c).accepts (wires c 14 27) (fun _ => True))
    (bound : counter c ≤ 39) :
    c 34 = eligible (counter c) (indexByte c) ∧
    portSampleChallenge c "nxt" = bits (counter c + (eligible (counter c) (indexByte c)).toNat) 6 := by
  have y : wires c 0 8 = bits (indexByte c) 8 := by simpa [indexByte] using MatrixRows.wireBits c 0 8
  have n : wires c 8 6 = bits (counter c) 6 := MatrixRows.wireBits c 8 6
  have hy : indexByte c < 256 := bitValue_lt _ _
  have hn : counter c < 64 := by lia
  have done : ∀ k : Fin 40, let bs := bits k.val 6
      (((bs[0]! &&& bs[1]!) &&& (bs[2]! &&& bs[5]!)) &&& (~~~bs[3]! &&& ~~~bs[4]!)) =
        decide (k.val = 39) := by decide
  have flag (k : Fin 40) (v : Nat) :
      (decide (v ≤ (k.val+217)%256) &&& ~~~(decide (k.val = 39))) = eligible k.val v := by
    change (decide (v ≤ (k.val+217)%256) && !(decide (k.val = 39))) = _
    by_cases h : k.val = 39
    · simp [h, eligible]
    · have lt : k.val < 39 := by lia
      simp [h, lt, eligible, Nat.mod_eq_of_lt (by lia : k.val+217 < 256), Nat.add_comm]
  have evalEff : portSampleChallenge c "eff" = [eligible (counter c) (indexByte c)] ∧
      portSampleChallenge c "nxt" = bits (counter c + (eligible (counter c) (indexByte c)).toNat) 6 := by
    simp only [portSampleChallenge, (accepted_eval accepted).2]
    simp only [SampleChallenge, Program.eval_allocate, sc, y, n,
      Program.eval_bind, Program.eval_pure, constant_bits, eval_and]
    simp (disch := simp) only [Gates.eval_add, Gates.eval_sub, value_append, value_bits, Nat.reducePow,
      done ⟨counter c, by lia⟩, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hy, value, bits_length,
      Nat.mul_zero, Nat.add_zero]
    change [decide (indexByte c ≤ (counter c+217)%256) &&& ~~~(decide (counter c = 39))] = _ ∧
      bits (counter c + (decide (indexByte c ≤ (counter c+217)%256) &&& ~~~(decide (counter c = 39))).toNat) 6 = _
    rw [flag ⟨counter c, by lia⟩]
    exact ⟨rfl,rfl⟩
  exact ⟨List.cons.inj ((eff_column c).symm.trans evalEff.1) |>.1, evalEff.2⟩

abbrev countAt (u : Nat) := counter (scCol stack i u)
abbrev byteAt (u : Nat) := indexByte (scCol stack i u)

variable {stack i}

theorem count_zero (rows : RowWiring stack i) : countAt stack i 0 = 0 := by
  exact MatrixRows.counter_read rows.seed

private theorem copied (rows : RowWiring stack i) (u : Nat) (hu : u < 511)
    (hn : countAt stack i u ≤ 39) :
    countAt stack i (u+1) =
      countAt stack i u + (eligible (countAt stack i u) (byteAt stack i u)).toNat := by
  have step := (rows.copy u hu).trans (sc_ports _ (rows.accept u (by lia)) hn).2
  refine (MatrixRows.counter_read step).trans (Nat.mod_eq_of_lt ?_)
  change counter (scCol stack i u) ≤ 39 at hn
  have := Bool.toNat_le (eligible (counter (scCol stack i u)) (indexByte (scCol stack i u)))
  lia

theorem reachable (rows : RowWiring stack i) (u : Nat) (hu : u < 512) :
    countAt stack i u ≤ 39 := by
  induction u with
  | zero => rw [count_zero rows]; decide
  | succ u ih =>
    have prev := ih (by lia)
    rw [copied rows u (by lia) prev]
    unfold eligible
    by_cases h : countAt stack i u < 39 ∧ byteAt stack i u ≤ 217 + countAt stack i u
    · simp [h]
    · simpa [h] using prev

theorem count_step (rows : RowWiring stack i) (u : Nat) (hu : u < 511) :
    counter (scCol stack i (u+1)) = counter (scCol stack i u) +
      (eligible (counter (scCol stack i u)) (indexByte (scCol stack i u))).toNat :=
  copied rows u hu (reachable rows u (by lia))

end MldsaGkr.Bridge.BallChoices
