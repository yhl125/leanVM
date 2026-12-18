import MldsaGkr.Bridge.StatementLeaf.Sponge
import MldsaGkr.Bridge.SignatureHash.Wiring
import MldsaGkr.Bridge.StatementTree

namespace MldsaGkr.Bridge.StatementLeaf
open StatementTree SignatureHash Records

def octet (w : UInt64) (j : Nat) : UInt8 := ⟨w.toBitVec.extractLsb' (8*j) 8⟩

theorem pack_octets (w : UInt64) : packLE (octet w) = w := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have range8 : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp only [packLE, range8, List.foldl_cons, List.foldl_nil, octet, Nat.reduceMul,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  interval_cases z <;> simp +decide

theorem pack_congr {f g : Nat → UInt8} (h : ∀ j < 8, f j = g j) : packLE f = packLE g := by
  have range8 : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp (disch := decide) only [packLE, range8, List.foldl_cons, List.foldl_nil, h]

def position (n : Shape) (i : Fin n.size) : Fin (2^n.depth) :=
  ⟨i.val, n.pow_depth.symm ▸ i.isLt⟩

def stackBits (n : Shape) (stack : Nat → UInt64) : Stack n.size :=
  fun a => (stack a.val).toBitVec

def input (n : Shape) (stack : Nat → UInt64) (i : Fin n.size) :=
  leaves n (decodedRows n (stackBits n stack)) i.val

theorem input_size (n : Shape) (stack : Nat → UInt64) (i : Fin n.size) :
    (input n stack i).size = 1392 := by
  change (leaf _ _ _).size = _
  simp [leaf]

def indexWord (real : Bool) (i : Nat) : UInt64 :=
  (i.toUInt64 <<< 32) ||| (if real then 0x722f6661 else 0x702f6661)

def block (n : Shape) (stack : Nat → UInt64) (i : Fin n.size) (b l : Nat) : UInt64 :=
  let off := 17*b+l
  let raw := rawWord stack (position n i)
  if 17 ≤ l then 0
  else if off = 0 then 0x656c2f6173646c6d
  else if off = 1 then indexWord (decide (i.val < n.val)) i.val
  else if off < 166 then raw Field.pk.base (off-2)
  else if off < 170 then raw Field.msg.base (off-166)
  else if off < 174 then raw Field.sig.base (off-170)
  else if off = 174 then 1
  else if off = 186 then top else 0

theorem raw_byte (n : Shape) (stack : Nat → UInt64) (i : Fin n.size)
    (f : Field) (w j : Nat) (hj : j < 8) (hw : 8*w+j < f.bytes) :
    (readField (stackBits n stack) i f).data[8*w+j]! =
      octet (rawWord stack (position n i) f.base w) j := by
  have a : (f.base+8*(8*w+j))/64 = f.base/64+w := by
    cases f <;> simp only [Field.base] <;> lia
  have z : (f.base+8*(8*w+j))%64 = 8*j := by
    cases f <;> simp only [Field.base] <;> lia
  have bound : 8*w+j < (readField (stackBits n stack) i f).data.size := by simpa [readField] using hw
  rw [getElem!_pos (readField (stackBits n stack) i f).data (8*w+j) bound]
  simp only [readField,
    Array.getElem_ofFn, sourceByte, address, octet, stackBits, rawWord, word,
    position, n.pow_depth, a, z]

end MldsaGkr.Bridge.StatementLeaf
