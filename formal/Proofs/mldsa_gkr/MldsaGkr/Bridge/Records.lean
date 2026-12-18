import MldsaGkr.Rows.Response
import MldsaGkr.Rows.Hint

namespace MldsaGkr.Bridge.Records
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Rows

/-- The native power-of-two stack has 65,536 word slots per padded position. -/
abbrev Stack (P : Nat) := Fin (P * 65536) → BitVec 64

inductive Field where
  | pk | msg | sig

def Field.base : Field → Nat
  | .pk => 770048
  | .msg => 2396160
  | .sig => 524288

def Field.bytes : Field → Nat
  | .pk => 1312
  | .msg => 32
  | .sig => 2420

variable {P : Nat} (g : Stack P) (i : Fin P)

/-- Include the block base before taking the quotient and interleave positions. -/
def address (f : Field) (t : Fin (8*f.bytes)) : Fin (P * 65536) :=
  let w := (f.base + t.val) / 64
  ⟨i.val + P*w, calc
    _ < P*(w+1) := by rw [Nat.mul_succ]; lia
    _ ≤ P*65536 := Nat.mul_le_mul_left _ (by
      have ht := t.isLt
      cases f <;> simp [w, Field.base, Field.bytes] at * <;> lia)⟩

def sourceBit (f : Field) (t : Fin (8*f.bytes)) : Bool :=
  (g (address i f t)).getLsbD ((f.base + t.val) % 64)

/-- The aligned byte lies entirely in the word containing its first bit. -/
def sourceByte (f : Field) (j : Fin f.bytes) : UInt8 :=
  let first : Fin (8*f.bytes) := ⟨8*j.val, by have := j.isLt; lia⟩
  ⟨(g (address i f first)).extractLsb' ((f.base + first.val) % 64) 8⟩

def readField (f : Field) : Bytes := ⟨Array.ofFn (sourceByte g i f)⟩

private theorem read_size (f : Field) : (readField g i f).size = f.bytes := by
  simp [readField, ByteArray.size]

private theorem read_byte (f : Field) (j : Nat) (hj : j < f.bytes) :
    (readField g i f)[j]! = sourceByte g i f ⟨j, hj⟩ := by
  rw [getElem!_pos _ _ (by rw [read_size]; exact hj)]
  exact Array.getElem_ofFn ..

theorem raw_lengths :
    (readField g i .pk).size = 1312 ∧ (readField g i .msg).size = 32 ∧
    (readField g i .sig).size = 2420 :=
  ⟨read_size g i .pk, read_size g i .msg, read_size g i .sig⟩

theorem raw_bits (f : Field) (t : Fin (8*f.bytes)) :
    (BytesToBits (readField g i f))[t.val]! = sourceBit g i f t := by
  let j : Fin f.bytes := ⟨t.val/8, by have := t.isLt; lia⟩
  let first : Fin (8*f.bytes) := ⟨8*j.val, by have := j.isLt; lia⟩
  have hw : (f.base + first.val)/64 = (f.base + t.val)/64 := by
    cases f <;> simp [first, j, Field.base] <;> lia
  have ha : address i f first = address i f t := by
    apply Fin.ext
    change i.val + P*((f.base + first.val)/64) = _
    rw [hw]
    rfl
  have hb : (f.base + 8*(t.val/8))%64 + t.val%8 = (f.base + t.val)%64 := by
    cases f <;> simp [Field.base] <;> lia
  rw [get_bytesToBits _ _ (by rw [read_size]; exact t.isLt), read_byte g i f (t.val/8) j.isLt]
  change ((g (address i f first)).extractLsb' _ 8).getLsbD (t.val%8) = _
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true,
    Bool.true_and, ha, hb, sourceBit]

def zBytes : ZBytes :=
  ⟨(readField g i .sig).extract 32 2336, by
    rw [ByteArray.size_extract, (raw_lengths g i).2.2]; decide⟩

theorem raw_z (p : Fin l) (j : Fin n) (b : Fin 18) :
    zColumns (zBytes g i) p j b.val =
      sourceBit g i .sig ⟨256 + 18*(256*p.val+j.val) + b.val, by
        have hp : p.val < 4 := p.isLt
        have hj : j.val < 256 := j.isLt
        change _ < 8*2420; lia⟩ := by
  have hp : p.val < 4 := p.isLt
  have hj : j.val < 256 := j.isLt
  let t := 4608*p.val + 18*j.val + b.val
  have ht : t < 8*2304 := by dsimp [t]; lia
  change (BytesToBits ((readField g i .sig).extract 32 (32+2304)))[t]! = _
  rw [bytesToBits_extract _ 32 2304 t (by rw [(raw_lengths g i).2.2]; decide) ht]
  have he : 8*32+t = 256 + 18*(256*p.val+j.val) + b.val := by dsimp [t]; lia
  rw [he]
  exact raw_bits g i .sig ⟨_, by change _ < 8*2420; lia⟩

private theorem extract_byte (v : Bytes) (a z j : Nat) (hj : j < (v.extract a z).size) :
    (v.extract a z)[j]! = v[a+j]! := by
  rw [getElem!_pos (v.extract a z) j hj, ByteArray.getElem_extract,
    getElem!_pos v (a+j) (ByteArray.getElem_extract_aux hj)]

private theorem hint_sources (sig : Bytes) (hs : sig.size = 2420)
    (byte : Fin 2420 → UInt8) (hb : ∀ j (hj : j < 2420), sig[j]! = byte ⟨j, hj⟩) :
    (sig.extract 2336 2420).size = 84 ∧
    (∀ (s : Fin 80) (y py : UInt8), Hints.Source (sig.extract 2336 2420) s.val y py ↔
      y = byte ⟨2336+s.val, by lia⟩ ∧
      py = if s.val = 0 then 0 else byte ⟨2336+(s.val-1), by lia⟩) ∧
    (∀ e : Fin 4, Hints.endpoint (sig.extract 2336 2420) e.val =
      byte ⟨2416+e.val, by lia⟩) := by
  have len : (sig.extract 2336 2420).size = 84 := by rw [ByteArray.size_extract, hs]; decide
  have get (j : Nat) (hj : j < 84) :
      (sig.extract 2336 2420)[j]! = byte ⟨2336+j, by lia⟩ :=
    (extract_byte sig 2336 2420 j (by lia)).trans (hb _ (by lia))
  refine ⟨len, ?_, ?_⟩
  · intro s y py
    simp only [Hints.Source, s.isLt, true_implies, get s.val (by lia), get (s.val-1) (by lia)]
  · intro e
    simp only [Hints.endpoint, ω, get (80+e.val) (by lia)]
    exact congrArg byte (Fin.ext (by change 2336+(80+e.val) = 2416+e.val; lia))

theorem raw_hint :
    ((readField g i .sig).extract 2336 2420).size = 84 ∧
    (∀ (s : Fin 80) (y py : UInt8), Hints.Source ((readField g i .sig).extract 2336 2420) s.val y py ↔
      y = sourceByte g i .sig ⟨2336+s.val, by change _ < 2420; lia⟩ ∧
      py = if s.val = 0 then 0 else
        sourceByte g i .sig ⟨2336+(s.val-1), by change _ < 2420; lia⟩) ∧
    (∀ e : Fin 4, Hints.endpoint ((readField g i .sig).extract 2336 2420) e.val =
      sourceByte g i .sig ⟨2416+e.val, by change _ < 2420; lia⟩) :=
  hint_sources (readField g i .sig) (read_size g i .sig) (sourceByte g i .sig) (read_byte g i .sig)

end MldsaGkr.Bridge.Records
