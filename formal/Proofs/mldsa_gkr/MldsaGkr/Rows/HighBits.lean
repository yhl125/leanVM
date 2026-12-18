import MldsaGkr.Rows.Packing
import MldsaGkr.Rows.Templates

namespace MldsaGkr.Rows
open MLDSA.Spec MLDSA.Lemmas.ZEncoding

/-- One six-bit Rounding.digit affine port per row, in polynomial/coefficient order. -/
abbrev Digits := Fin k → Fin n → BitVec 6

/-- The 48 primary bits and 141 AND outputs occupy the same 189-column row
    used by RDRow. Reading the circuit preserves its affine digit port. -/
abbrev CommittedRounding := Fin k → Fin n → BitVec 189

def rdPort (rows : CommittedRounding) (i : Fin k) (j : Fin n) :=
  let col := (rows i j).getLsbD
  port "digit" ((Rounding col).read col 48).2

def rdDigits (rows : CommittedRounding) : Digits := fun i j =>
  BitVec.ofNat 6 (bitValue (fun b => (rdPort rows i j)[b]!) 6)

private theorem digit_bit (rows : CommittedRounding) (i : Fin k) (j : Fin n) (b : Fin 6) :
    (rdDigits rows i j).getLsbD b.val = (rdPort rows i j)[b.val]! := by
  let f : Nat → Bool := fun t => (rdPort rows i j)[t]!
  change ((bitValue f 6) % 2^6).testBit b.val = f b.val
  rw [Nat.mod_eq_of_lt (bitValue_lt f 6), bitValue_testBit _ _ _ b.isLt]

def rdCoefficients (d : Digits) : IntPolyVec k :=
  Vector.ofFn fun i => Vector.ofFn fun j => ((d i j).toNat : Int)

/-- local permutations for c̃' blocks 0 through 6. -/
def challengePermutation (b : Nat) := 8*((11+b)/2) + 6 + (11+b)%2

abbrev KeccakBits := Nat → Nat → Nat → Bool

/-- The head receives the block directly. A continuation XORs the block with the
    preceding permutation output, so XORing those two state bits recovers the block. -/
def absorbed (input output : KeccakBits) (b lane bit : Nat) :=
  if b = 0 then input (challengePermutation b) lane bit
  else (input (challengePermutation b) lane bit).xor (output (challengePermutation (b-1)) lane bit)

/-- HighBits word served to this rate lane by the three cases in the hash block table. -/
def w1Lane (b lane : Nat) : Option Nat :=
  if lane < 17 then
    if b = 0 then if 8 ≤ lane then some (lane-8) else none
    else if b ≤ 5 then some (17*b-8+lane)
    else if b = 6 ∧ lane < 2 then some (94+lane) else none
  else none

def W1LWiring (rows : CommittedRounding) (highBits : Nat → Bool) (input output : KeccakBits) : Prop :=
  (∀ (i : Fin k) (j : Fin n) (b : Fin 6),
    highBits (6*(256*i.val+j.val)+b.val) = (rdPort rows i j)[b.val]!) ∧
  ∀ (b : Fin 7) (lane : Fin 17) (z : Fin 64) (word : Nat),
    w1Lane b.val lane.val = some word →
    absorbed input output b.val lane.val z.val = highBits (64*word+z.val)

/-- Read the 768 bytes immediately following μ in the SHAKE256 rate blocks. -/
def absorbedW1Bytes (input output : KeccakBits) : Bytes :=
  bytesFromBits 768 fun p => absorbed input output ((512+p)/1088) ((512+p)%1088/64) ((512+p)%64)

theorem w1_wiring (rows : CommittedRounding) (highBits : Nat → Bool) (input output : KeccakBits)
    (hw : W1LWiring rows highBits input output) :
    absorbedW1Bytes input output = w1Encode (rdCoefficients (rdDigits rows)) := by
  have highBit_eq (i : Fin k) (j : Fin n) (b : Fin 6) :=
    (hw.1 i j b).trans (digit_bit rows i j b).symm
  generalize rdDigits rows = d at highBit_eq ⊢
  let w := rdCoefficients d
  have hs : (w1Encode w).size = 768 := by
    have he := Packing.total_bits w
    rw [← Packing.w1_bits, size_bytesToBits] at he
    lia
  apply bytesToBits_injective (by simpa [absorbedW1Bytes] using hs.symm)
  intro p hp
  have hp' : p < 6144 := by simpa [absorbedW1Bytes] using hp
  rw [absorbedW1Bytes, bytesFromBits_bits _ _ _ hp', Packing.w1_bits]
  let i : Fin k := ⟨p/1536, by simp only [k]; lia⟩
  let j : Fin n := ⟨p/6%256, by simp only [n]; lia⟩
  let t : Fin 6 := ⟨p%6, Nat.mod_lt _ (by decide)⟩
  let block : Fin 7 := ⟨(512+p)/1088, by lia⟩
  let lane : Fin 17 := ⟨(512+p)%1088/64, by lia⟩
  let z : Fin 64 := ⟨(512+p)%64, Nat.mod_lt _ (by decide)⟩
  have hwrd : w1Lane block.val lane.val = some (p/64) := by
    dsimp only [block, lane, w1Lane]
    split_ifs <;> (try congr 1) <;> lia
  have off : 64*(p/64)+z.val = p := by dsimp [z]; lia
  have pos : 6*(256*i.val+j.val)+t.val = p := by dsimp [i,j,t]; lia
  calc
    _ = highBits (64*(p/64)+z.val) := hw.2 block lane z _ hwrd
    _ = highBits (6*(256*i.val+j.val)+t.val) := by rw [off, pos]
    _ = (d i j).getLsbD t.val := highBit_eq i j t
    _ = (Packing.ordered w)[p]! := by
      rw [← pos, Packing.get_bit w _ _ _ i.isLt j.isLt t.isLt]
      simp [w, rdCoefficients, getElem!_pos, i.isLt, j.isLt, BitVec.getLsbD]

end MldsaGkr.Rows
