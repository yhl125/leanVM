import MldsaGkr.Verifier.Sets.Rows
import MldsaGkr.Bridge.Sets.Chains

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open MldsaGkr.Bridge.Sets (slots streams trCount ballStart leafStart nodeStart)
open MldsaGkr.Bridge.SignatureHash (slot)
open LeanVM.Parameters

theorem stepCount (v : Variant) (n : Bridge.StatementTree.Shape) :
    2^(height v n) = n.size * slots (params v) := by
  rw [height,laneHeight,pow_add,n.pow_depth]
  cases v <;> rfl

def iw (v : Variant) (t l : Nat) := slots (params v) * l + t

def term (v : Variant) (e l : Nat) :=
  let j := 25*e+l
  slots (params v) * (50+j%14) + j/14

def starts (v : Variant) :=
  let a := params v
  [0, trCount a, trCount a + 1, ballStart a, leafStart a, nodeStart a]

def heads (v : Variant) := (List.range (streams (params v))).map (8*·) ++ (starts v).map slot

def block (v : Variant) (n p i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) : E := Id.run do
  let a := params v
  let s := streams a
  let raw := fun field k => word i (base v (13+field)/64+k)
  let pk := a.pkBytes / 8
  let ct := a.challengeBytes / 8
  if t%8 < 6 then
    if t%8 != 0 then return 0
    if l < 4 then return raw 0 l
    if l = 4 then return lit ((t/8)%a.l + (t/8/a.l)*256 + 31*65536)
    return if l = 20 then lit (2^63) else 0
  if l ≥ 17 then return 0
  let b := 2*(t/8)+t%2
  let padded := fun (j endWord tag : Nat) =>
    lit ((if j*17+l = endWord then tag else 0) + (if j = endWord/17 ∧ l = 16 then 2^63 else 0))
  if b < trCount a then
    let off := 17*b+l
    return (if off < pk then raw 0 off else 0) + padded b pk 31
  if b = trCount a then
    if l < 8 then return word i (term v s l)
    if l < 13 then return raw 3 (l-8) + (if l = 12 then lit (31*65536) else 0)
    return if l = 16 then lit (2^63) else 0
  if b < ballStart a then
    let j := b-(trCount a+1)
    let off := 17*j+l
    if off < 8 then return word i (term v (s+1) off)
    return (if off < 8+16*a.k then raw 4 (off-8) else 0) + padded j (8+16*a.k) 31
  if b = ballStart a then
    return (if l < ct then raw 2 l else 0) + padded 0 ct 31
  if b < leafStart a then return 0
  if b < nodeStart a then
    let j := b-leafStart a
    let off := 17*j+l
    let value := if off = 0 then lit (Data.stem v + 0x656c*2^48)
      else if off = 1 then lit ((if i < n then 0x722f6661 else 0x702f6661) + i*2^32)
      else if off < 2+pk then raw 0 (off-2)
      else if off < 6+pk then raw 1 (off-2-pk)
      else if off < 6+pk+ct then raw 2 (off-6-pk)
      else 0
    return value + padded j (6+pk+ct) 1
  if l = 0 then return lit (Data.stem v + (if i = 0 then 0x7473 else 0x6f6e)*2^48)
  if l = 1 then return lit (if i = 0 then 0x31762f746d else 0x31762f6564)
  if l = 16 then return lit (2^63)
  if i = 0 then
    if l = 2 then return lit (n+p*2^32)
    if l = 3 || l = 8 then return lit 1
    if l < 8 then return word 1 (term v (s+5) (l-4))
  else
    if l < 10 then
      let child := 2*i+(l-2)/4
      return word (child % 2^p) (term v (if child < 2^p then s+5 else s+4) ((l-2)%4))
    if l = 10 then return lit 1
  return 0

def zeroOutput := LeanVM.Semantics.keccakF1600 (Vector.replicate 25 0)

def output (v : Variant) (n p i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) : E := Id.run do
  let a := params v
  let s := streams a
  if t%8 < 6 then
    if t/8 ≥ s then return lit (zeroOutput[l]!.toNat)
    return word i (if t%8 < 5 then iw v (t+1) l else term v (t/8) l)
  let b := 2*(t/8)+t%2
  if b > nodeStart a then return lit (zeroOutput[l]!.toNat)
  if b+1 = ballStart a ∧ l < a.challengeBytes/8 then return word i (base v 15/64+l)
  let ends := (starts v).tail ++ [nodeStart a+1]
  if let some e := ends.idxOf? (b+1) then return word i (term v (s+e) l)
  let next := slot (b+1)
  return word i (iw v next l) + block v n p i next l word lit

end MldsaGkr.Verifier.Sets
