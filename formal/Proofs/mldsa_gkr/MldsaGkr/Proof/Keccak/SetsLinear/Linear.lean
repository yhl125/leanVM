import MldsaGkr.Proof.Keccak.Linear
import MldsaGkr.Proof.Keccak.Sets.Table

namespace MldsaGkr.Proof.Keccak.SetsLinear
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Profiles (Variant)
open MldsaGkr.Proof.Sets (variant)
open MldsaGkr.Proof.Keccak.Sets
open Bridge.Sets (Stack slots streams trCount ballStart leafStart nodeStart)
open Bridge.SignatureHash (slot)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset

namespace Native
open Verifier.Sets

-- One pattern for word taps, sparse rows and field elements.
def block {W : Type} [Zero W] (add : W → W → W) (v : Variant) (n p i t l : Nat)
    (word : Nat → Nat → W) (lit : Nat → W) : W := Id.run do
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
    return add (if off < pk then raw 0 off else 0) (padded b pk 31)
  if b = trCount a then
    if l < 8 then return word i (term v s l)
    if l < 13 then return add (raw 3 (l-8)) (if l = 12 then lit (31*65536) else 0)
    return if l = 16 then lit (2^63) else 0
  if b < ballStart a then
    let j := b-(trCount a+1)
    let off := 17*j+l
    if off < 8 then return word i (term v (s+1) off)
    return add (if off < 8+16*a.k then raw 4 (off-8) else 0) (padded j (8+16*a.k) 31)
  if b = ballStart a then
    return add (if l < ct then raw 2 l else 0) (padded 0 ct 31)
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
    return add value (padded j (6+pk+ct) 1)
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

def output {W : Type} [Zero W] (add : W → W → W) (v : Variant) (n p i t l : Nat)
    (word : Nat → Nat → W) (lit : Nat → W) : W := Id.run do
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
  return add (word i (iw v next l)) (block add v n p i next l word lit)

end Native

variable (p : Params) (hp : Wide p)

theorem program_block (n d i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) :
    Verifier.Sets.block (variant p hp) n d i t l word lit =
    Native.block (· + ·) (variant p hp) n d i t l word lit := rfl

theorem program_output (n d i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) :
    Verifier.Sets.output (variant p hp) n d i t l word lit =
    Native.output (· + ·) (variant p hp) n d i t l word lit := rfl

abbrev embedLane := Keccak.embedLane

theorem embed_xor (x y : UInt64) : embedLane (x ^^^ y) = embedLane x + embedLane y :=
  Keccak.embed_xor x y

theorem embed_zero : embedLane 0 = 0 := Keccak.embed_zero
theorem embed_lit (c : Nat) : embedLane c.toUInt64 = eOfNat c := Keccak.embed_lit c

private theorem pure_id {α} (a : α) : (pure a : Id α) = a := rfl

set_option maxHeartbeats 900000

theorem map_block {A B : Type} [Zero A] [Zero B] (a : A → A → A) (b : B → B → B)
    (f : A → B) (z : f 0 = 0) (plus : ∀ x y, f (a x y) = b (f x) (f y))
    (v : Variant) (n d i t l : Nat) (w : Nat → Nat → A) (c : Nat → A) :
    f (Native.block a v n d i t l w c) =
      Native.block b v n d i t l (fun i j => f (w i j)) (fun k => f (c k)) := by
  simp only [Native.block,Id.run,pure_id,apply_ite f,z,plus]

theorem map_output {A B : Type} [Zero A] [Zero B] (a : A → A → A) (b : B → B → B)
    (f : A → B) (z : f 0 = 0) (plus : ∀ x y, f (a x y) = b (f x) (f y))
    (v : Variant) (n d i t l : Nat) (w : Nat → Nat → A) (c : Nat → A) :
    f (Native.output a v n d i t l w c) =
      Native.output b v n d i t l (fun i j => f (w i j)) (fun k => f (c k)) := by
  delta Native.output
  dsimp only [Id.run,pure_id]
  cases ((Verifier.Sets.starts v).tail ++ [nodeStart (Verifier.Sets.params v)+1]).idxOf? (2*(t/8)+t%2+1)
    <;> simp only [apply_ite f,plus,map_block a b f z plus]

theorem block_embed (n d i t l : Nat) (w : Nat → Nat → UInt64) :
    Native.block (· + ·) (variant p hp) n d i t l (fun i j => embedLane (w i j)) eOfNat =
      embedLane (Native.block (· ^^^ ·) (variant p hp) n d i t l w Nat.toUInt64) :=
  (map_block _ _ embedLane embed_zero embed_xor _ _ _ _ _ _ _ Nat.toUInt64).symm

theorem output_embed (n d i t l : Nat) (w : Nat → Nat → UInt64) :
    Verifier.Sets.output (variant p hp) n d i t l (fun i j => embedLane (w i j)) eOfNat =
      embedLane (Native.output (· ^^^ ·) (variant p hp) n d i t l w Nat.toUInt64) := by
  rw [program_output]
  exact (map_output _ _ embedLane embed_zero embed_xor _ _ _ _ _ _ _ Nat.toUInt64).symm

theorem split_output (n d i t l : Nat) (w : Nat → Nat → E) (c : Nat → E) :
    Verifier.Sets.output (variant p hp) n d i t l w c =
      Verifier.Sets.output (variant p hp) n d i t l w (fun _ => 0) +
      Verifier.Sets.output (variant p hp) n d i t l (fun _ _ => 0) c := by
  let w' := fun i a => (w i a, (0 : E))
  let c' := fun k => ((0 : E), c k)
  let add := fun (x : E × E) => x.1 + x.2
  have h := map_output (· + ·) (· + ·) add (by simp [add])
    (fun x y => by simp only [add,Prod.fst_add,Prod.snd_add]; ring) (variant p hp) n d i t l w' c'
  have fst := map_output (· + ·) (· + ·) Prod.fst rfl (fun _ _ => rfl)
    (variant p hp) n d i t l w' c'
  have snd := map_output (· + ·) (· + ·) Prod.snd rfl (fun _ _ => rfl)
    (variant p hp) n d i t l w' c'
  simp only [program_output]
  simpa only [add,w',c',zero_add,add_zero] using h.symm.trans (congrArg₂ (· + ·) fst snd)

set_option maxRecDepth 8192

variable (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth))

def readWord (i a : Nat) := (Keccak.Sets.qk n g (i + 2^n.depth*a)).lane

def laneValue (inst : List E) (l : Fin 25) : E :=
  ∑ i ∈ range (2^n.depth), ∑ t ∈ range (slots p),
    (eqKernel inst).toArray.getD (i+2^n.depth*t) 0 *
      (Verifier.Sets.output (variant p hp) n.val n.depth i t l
        (fun j a => embedLane (readWord n g j a)) (fun _ => 0) +
       Verifier.Sets.output (variant p hp) n.val n.depth i t l (fun _ _ => 0) eOfNat)

theorem laneValue_eq {inst : List E} (hi : inst.length = Verifier.Sets.height (variant p hp) n)
    (l : Fin 25) : laneValue p hp n g inst l =
      stepMle (Verifier.Sets.height (variant p hp) n) inst (Keccak.Sets.wiredK p hp n g · l) := by
  rw [laneValue,stepMle,Keccak.Sets.stepCount p hp,Nat.mul_comm (2^n.depth),Finset.sum_range_mul,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro i h
  have ht' := mem_range.mp ht
  have hi' := mem_range.mp h
  have pos := Nat.two_pow_pos n.depth
  have lt : i+2^n.depth*t < 2^inst.length := by
    rw [hi,Keccak.Sets.stepCount p hp]
    calc
      _ < 2^n.depth*(t+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ht'
  rw [←split_output, Nat.add_comm (2^n.depth*t) i]
  apply congrArg₂ (· * ·)
  · simp [Array.getD_eq_getD_getElem?, ←List.getD_eq_getElem?_getD, eqKernel_getD,lt]
  · delta Keccak.Sets.wiredK
    rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hi', Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi',zero_add,Keccak.Sets.wired_exact]
    have e : (fun j a => embedLane (readWord n g j a)) =
        (fun j a => ofK (Keccak.Sets.qk n g (j+2^n.depth*a))) := rfl
    rw [e]

end MldsaGkr.Proof.Keccak.SetsLinear
