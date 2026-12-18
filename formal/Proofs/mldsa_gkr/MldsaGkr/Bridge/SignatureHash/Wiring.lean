import MldsaGkr.Bridge.SignatureHash.Sponge
import MldsaGkr.Bridge.Permutation
import MldsaGkr.Bridge.Records
import MldsaGkr.Rows.HighBits

namespace MldsaGkr.Bridge.SignatureHash
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Rows Permutation MldsaGkr.PermutationSpec.Protocol.KeccakGkr

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

def word (w : Nat) := stack (i.val + 2^p*w)

def record (f : Records.Field) := Records.readField (fun a => (stack a.val).toBitVec) i f

theorem record_size (f : Records.Field) : (record stack i f).size = f.bytes := by
  simp [record, Records.readField, ByteArray.size]

theorem record_bit (f : Records.Field) (t : Nat) (ht : t < 8*f.bytes) :
    (BytesToBits (record stack i f))[t]! = bit (word stack i (f.base/64+t/64)) (t%64) := by
  rw [record, Records.raw_bits (fun a => (stack a.val).toBitVec) i f ⟨t,ht⟩]
  change bit (word stack i ((f.base+t)/64)) ((f.base+t)%64) = _
  have w : (f.base+t)/64 = f.base/64+t/64 := by cases f <;> simp only [Records.Field.base] <;> lia
  have z : (f.base+t)%64 = t%64 := by cases f <;> simp only [Records.Field.base] <;> lia
  rw [w,z]

def terminal (e : Nat) : KeccakState := Vector.ofFn fun l =>
  let s := 25*e+l.val
  word stack i (s/14+128*(50+s%14))

def slot (g : Nat) := 8*(g/2)+6+g%2

def stateAt (t : Nat) (s : Fin 2) :=
  committedState stack i ⟨t%128, Nat.mod_lt _ (by decide)⟩ s

def outAt (t : Nat) := roundsFrom 12 12 (stateAt stack i t 1)

def rawWord (base w : Nat) := word stack i (base/64+w)
def rawBit (base t : Nat) := bit (rawWord stack i base (t/64)) (t%64)

def rdRows : CommittedRounding := fun r j =>
  BitVec.ofNat 189 (bitValue (fun c => rawBit stack i (1447936+1024*c) (256*r.val+j.val)) 189)

abbrev top : UInt64 := 0x8000000000000000

def trBlock (b l : Nat) : UInt64 :=
  if l ≥ 17 then 0 else if 17*b+l < 164 then rawWord stack i 770048 (17*b+l)
  else if b = 9 ∧ l = 11 then 31 else if b = 9 ∧ l = 16 then top else 0

def muBlock (_b l : Nat) : UInt64 :=
  if l < 8 then (terminal stack i 16)[l]!
  else if l < 13 then rawWord stack i 1783296 (l-8) ^^^ (if l = 12 then 0x1f0000 else 0)
  else if l = 16 then top else 0

def challengeBlock (b l : Nat) : UInt64 :=
  let off := 17*b+l
  if l ≥ 17 then 0 else if off < 8 then (terminal stack i 17)[off]!
  else if off < 104 then rawWord stack i 1318912 (off-8)
  else if off = 104 then 31 else if b = 6 ∧ l = 16 then top else 0

def challengeTerminal : KeccakState := Vector.ofFn fun l =>
  if l.val < 4 then rawWord stack i 524288 l.val else (terminal stack i 18)[l.val]

/-- The second half's output is read through the continuation or terminal equation. -/
structure Chain (start count : Nat) (block : Nat → Nat → UInt64) (last : KeccakState) : Prop where
  first : ∀ b < count, stateAt stack i (slot (start+b)) 1 =
    roundsFrom 0 12 (stateAt stack i (slot (start+b)) 0)
  head : ∀ l : Fin 25, (stateAt stack i (slot start) 0)[l.val] = block 0 l.val
  continuation : ∀ b, b+1 < count → ∀ l : Fin 25,
    (outAt stack i (slot (start+b)))[l.val] =
      (stateAt stack i (slot (start+(b+1))) 0)[l.val] ^^^ block (b+1) l.val
  terminal : outAt stack i (slot (start+(count-1))) = last

abbrev TrWiring := Chain stack i 0 10 (trBlock stack i) (terminal stack i 16)
abbrev MuWiring := Chain stack i 10 1 (muBlock stack i) (terminal stack i 17)
abbrev ChallengeWiring := Chain stack i 11 7 (challengeBlock stack i) (challengeTerminal stack i)

def MessagePrefix : Prop := ∀ q < 320, rawBit stack i 1783296 q =
  if 16 ≤ q ∧ q < 272 then rawBit stack i 2396160 (q - 16) else false

def HighBits : Prop := ∀ (r : Fin k) (j : Fin n) (b : Fin 6),
  rawBit stack i 1318912 (6*(256*r.val+j.val)+b.val) = (rdPort (rdRows stack i) r j)[b.val]!

-- Both sponges have the same head, continuation and terminal equations.
theorem Chain.fold {stack : Nat → UInt64} {i : Fin (2^p)} {start count : Nat}
    {block : Nat → Nat → UInt64} {last : KeccakState}
    (wire : Chain stack i start count block last) (hc : 0 < count)
    (perm : KeccakState → KeccakState) (mix : KeccakState → Nat → KeccakState)
    (rounds : ∀ b < count, outAt stack i (slot (start+b)) =
      perm (stateAt stack i (slot (start+b)) 0))
    (lane : ∀ s b, b < count → ∀ l : Fin 25,
      (mix s b)[l.val] = s[l.val] ^^^ block b l.val) :
    (List.range count).foldl (fun s b => perm (mix s b)) (Vector.replicate 25 0) = last := by
  let run n := (List.range n).foldl (fun s b => perm (mix s b)) (Vector.replicate 25 0)
  have loop (b) (hb : b < count) : run (b+1) = outAt stack i (slot (start+b)) := by
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      have next : run (b+1) = perm (mix (run b) b) := by simp [run, List.range_succ]
      rw [next, rounds _ hb]
      apply congrArg perm
      apply Vector.ext
      intro l hl
      rw [lane _ _ hb ⟨l,hl⟩]
      cases b with
      | zero => simpa [run] using (wire.head ⟨l,hl⟩).symm
      | succ b =>
        rw [ih b (by lia) (by lia), wire.continuation b hb ⟨l,hl⟩, UInt64.xor_assoc,
          UInt64.xor_self, UInt64.xor_zero]
  have h := loop (count-1) (by lia)
  rw [show count-1+1 = count by lia] at h
  exact h.trans wire.terminal

theorem chain_hash {start count len : Nat} {block : Nat → Nat → UInt64} {last : KeccakState}
    (wire : Chain stack i start count block last) (m : Message) (hc : 0 < count)
    (size : (padded m).size = 1088*count) (hlen : len ≤ 136)
    (data : ∀ b < count, ∀ (l : Fin 25) (z : Fin 64), bit (block b l.val) z =
      if l.val < 17 then (padded m)[1088*b+(64*l.val+z.val)]! else false) :
    firstBytes last len = SHAKE256Bits m len := by
  have he : (List.range count).foldl (step m 1088) (Vector.replicate 25 0) = last := by
    apply wire.fold hc keccakF1600 (fun s b => absorb s fun j => (padded m)[1088*b+j]!)
    · exact fun b hb => permutation_eq_firstFamily _ i _ _ (wire.first b hb) rfl
    intro s b hb l
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    change bit _ z = bit _ z
    rw [absorb_bits _ _ l ⟨z,hz⟩, ← data b hb l ⟨z,hz⟩]
    simp only [bit, UInt64.toNat_xor, Nat.testBit_xor]
  rw [SHAKE256Bits, init_eq]
  change _ = (ShakeStream.squeeze ⟨(List.range ((padded m).size/1088)).foldl (step m 1088)
    (Vector.replicate 25 0),136,0⟩ len).1
  rw [size, Nat.mul_div_cancel_left _ (by decide : 0 < 1088), he, squeeze_eq _ _ hlen]

end MldsaGkr.Bridge.SignatureHash
