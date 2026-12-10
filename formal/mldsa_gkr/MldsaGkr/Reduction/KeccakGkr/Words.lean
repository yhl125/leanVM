import MldsaGkr.Bridge.PhysicalKeccak.Schedule
import MldsaGkr.Bridge.ConstraintWiring.Families

namespace MldsaGkr.Reduction.KeccakGkr.Native
open MldsaGkr.Bridge
open ConstraintWiring (iw term)

/-- Word taps and literals of wiring.rs, interpreted with XOR on lanes or addition in E. -/
def block {W : Type} [Zero W] (plus : W → W → W) (n p i t l : Nat) (word : Nat → Nat → W) (lit : Nat → W) : W :=
  let raw := fun (f : Records.Field) k => word i (f.base/64+k)
  let b := 2*(t/8) + t%8 - 6
  if t%8 < 6 then
    if t%8 ≠ 0 then 0 else if l < 4 then raw .pk l
    else if l = 4 then lit ((t/8)%4 + (t/32)*256 + 31*65536)
    else if l = 20 then lit (2^63) else 0
  else if l ≥ 17 then 0
  else if b < 10 then
    let off := 17*b+l
    if off < 164 then raw .pk off else if b = 9 ∧ l = 11 then lit 31
    else if b = 9 ∧ l = 16 then lit (2^63) else 0
  else if b = 10 then
    if l < 8 then word i (term 16 l)
    else if l < 13 then plus (word i (1783296/64+l-8)) (if l = 12 then lit (31*65536) else 0)
    else if l = 16 then lit (2^63) else 0
  else if b < 18 then
    let off := 17*(b-11)+l
    if off < 8 then word i (term 17 off)
    else if off < 104 then word i (1318912/64+off-8)
    else if off = 104 then lit 31
    else if b = 17 ∧ l = 16 then lit (2^63) else 0
  else if b = 18 then
    if l < 4 then raw .sig l else if l = 4 then lit 31 else if l = 16 then lit (2^63) else 0
  else if 20 ≤ b ∧ b ≤ 30 then
    let off := 17*(b-20)+l
    if off = 0 then lit 0x656c2f6173646c6d
    else if off = 1 then lit (StatementLeaf.indexWord (i < n) i).toNat
    else if off < 166 then raw .pk (off-2)
    else if off < 170 then raw .msg (off-166)
    else if off < 174 then raw .sig (off-170)
    else if off = 174 then lit 1 else if off = 186 then lit (2^63) else 0
  else if b = 31 then
    if l = 0 then lit (if i = 0 then 0x74732f6173646c6d else 0x6f6e2f6173646c6d)
    else if l = 1 then lit (if i = 0 then 0x00000031762f746d else 0x00000031762f6564)
    else if l = 16 then lit (2^63)
    else if i = 0 then
      if l = 2 then lit (n+p*2^32) else if l = 3 ∨ l = 8 then lit 1
      else if l < 8 then word 1 (term 21 (l-4)) else 0
    else if l < 10 then
      let child := 2*i+(l-2)/4
      word (child % 2^p) (term (if child < 2^p then 21 else 20) ((l-2)%4))
    else if l = 10 then lit 1 else 0
  else 0

def output {W : Type} [Zero W] (plus : W → W → W) (n p i t l : Nat) (word : Nat → Nat → W) (lit : Nat → W) : W := Id.run do
  if t%8 < 6 then return word i (if t%8 < 5 then iw (t+1) l else term (t/8) l)
  let b := 2*(t/8)+t%8-6
  if b = 17 && l < 4 then return word i (Records.Field.sig.base/64+l)
  if let some e := [(9,16),(10,17),(17,18),(19,19),(30,20),(31,21)].lookup b then
    return word i (term e l)
  let next := SignatureHash.slot (b+1)
  return plus (word i (iw next l)) (if b = 18 then 0 else block plus n p i next l word lit)

end MldsaGkr.Reduction.KeccakGkr.Native
