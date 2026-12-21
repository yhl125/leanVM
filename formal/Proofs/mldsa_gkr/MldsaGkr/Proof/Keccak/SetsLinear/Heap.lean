import MldsaGkr.Proof.Keccak.SetsLinear.Blocks
import MldsaGkr.Proof.Keccak.SetsLinear.TreeWords

namespace MldsaGkr.Proof.Keccak.SetsLinear
open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open MldsaGkr.Bridge
open Bridge.Sets (View raw bitAt position Stack slots streams)
open Bridge.SignatureHash (bit padded fold_bits padded_bit padded_size read_append bits_append firstBytes
  firstBytes_size firstBytes_bits slot)
open Reduction.Sets (shakeBlock zeroState)
open Rows.Parametric (Wide)
open Profiles (Variant)
open Proof.Sets (variant params_variant)

set_option maxRecDepth 16384

open Bridge.Sets (pickSet trCount chCount ballStart leafStart nodeStart terminal state out)
open Verifier.Sets (params base term iw)

open StatementHeap (byteLE)
open StatementTree (Wire Digest le32)
open StatementLeaf (pack_octets pack_congr octet pad pad_byte rateWord)

variable (p : Params) (hp : Wide p) (n : StatementTree.Shape) (g : Stack (2^n.depth)) (i : Fin (2^n.depth))

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

private def childWord (c l : Nat) :=
  readWord n g (c % 2^n.depth) (term (variant p hp)
    (if c < 2^n.depth then streams p+5 else streams p+4) l)

private theorem child_words (c : Nat) (hc : c < 2^n.depth+2^n.depth) :
    Words (Bridge.Sets.child p n.val g c).toArray 4 (childWord p hp n g c) := by
  have h (t : Nat) (ht : t < 2^n.depth) (e : Nat) :
      Words (StatementLeaf.digestBytes (terminal p (Bridge.Sets.view n.val g t) e)).toArray 4
        (fun l => readWord n g t (term (variant p hp) e l)) := by
    rw [Bridge.Sets.view_at n.val g ⟨t,ht⟩]
    let a := terminal p (position g ⟨t,ht⟩) e
    have hw := digest_words (fun j => a[j]!)
    refine ⟨hw.size,fun j hj k hk => ?_⟩
    rw [end_get p hp n g ⟨t,ht⟩ e j (by omega)]
    exact hw.atByte _ hj _ hk
  unfold Bridge.Sets.child childWord
  rw [show depth n.val = n.depth from rfl]
  by_cases lt : c < 2^n.depth
  · simp only [lt,ite_true,Nat.mod_eq_of_lt lt]
    exact h _ lt _
  · have e : c%2^n.depth=c-2^n.depth := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt lt),Nat.mod_eq_of_lt (by omega)]
    simp only [lt,ite_false,e]
    exact h _ (by omega) _

private def tag (header : Bool) :=
  ((if header then if p.k = 6 then "dsa65/stmt/v1" else "dsa87/stmt/v1"
    else if p.k = 6 then "dsa65/node/v1" else "dsa87/node/v1").toUTF8.data ++ Array.replicate 3 0)

private theorem tag_words (header : Bool) :
    Words (tag p header) 2 (fun j => if j = 0 then
      (Verifier.Sets.Data.stem (variant p hp) + (if header then 0x7473 else 0x6f6e)*2^48).toUInt64
      else (if header then 0x31762f746d else 0x31762f6564 : Nat).toUInt64) := by
  rcases hp with rfl|rfl <;> cases header <;> refine ⟨rfl,fun j hj k hk => ?_⟩ <;>
    interval_cases j <;> interval_cases k <;> rfl

private theorem header_eq (d : Digest) :
    Bridge.Sets.header p n.val d =
      tag p true ++ (((le32 n.val ++ le32 n.depth).toArray ++ (le32 1 ++ le32 0).toArray) ++ d.toArray) := by
  simp only [Bridge.Sets.header,tag,ite_true,Vector.toArray_append,Array.append_assoc]

private theorem node_eq (d e : Digest) :
    Bridge.Sets.node p d e = tag p false ++ (d.toArray ++ e.toArray) := by
  rw [Bridge.Sets.node,Vector.toArray_append]
  rfl

private theorem change_words {m q f} {f' : Nat → UInt64} (h : Words m q f) (e : ∀ j < q, f j = f' j) : Words m q f' :=
  ⟨h.size,fun j hj k hk => (h.atByte _ hj k hk).trans (congrArg (fun x => byteLE x k) (e j hj))⟩

private theorem root_words (cap : 17+n.depth ≤ 40) :
    Words (Bridge.Sets.header p n.val (Bridge.Sets.child p n.val g 1)) 8
      (fun l => if l = 0 then (Verifier.Sets.Data.stem (variant p hp) + 0x7473*2^48).toUInt64
        else if l = 1 then 0x31762f746d else if l = 2 then (n.val+n.depth*2^32).toUInt64
        else if l = 3 then 1 else readWord n g 1 (term (variant p hp) (streams p+5) (l-4))) := by
  have h : n.val < 2^32 := ((Bridge.Sets.capacity n.val).mp cap).trans_lt (by decide)
  have lt : 1 < 2^n.depth := by rw [n.pow_depth]; exact lt_of_lt_of_le (by decide : 1 < 16) (Nat.le_max_left ..)
  have hw := (tag_words p hp true).append (((pair_words n.val n.depth h).append
    (pair_words 1 0 (by decide))).append (child_words p hp n g 1 (by omega)))
  rw [header_eq]
  refine change_words hw ?_
  intro j hj
  change j < 8 at hj
  simp only [childWord,ite_eq_left lt,Nat.mod_eq_of_lt lt,ite_true]
  interval_cases j <;> simp

private theorem node_words :
    Words (Bridge.Sets.node p (Bridge.Sets.child p n.val g (2*i.val))
      (Bridge.Sets.child p n.val g (2*i.val+1))) 10
      (fun l => if l = 0 then (Verifier.Sets.Data.stem (variant p hp) + 0x6f6e*2^48).toUInt64
        else if l = 1 then 0x31762f6564 else childWord p hp n g (2*i.val+(l-2)/4) ((l-2)%4)) := by
  have hw := (tag_words p hp false).append ((child_words p hp n g (2*i.val) (by omega)).append
    (child_words p hp n g (2*i.val+1) (by omega)))
  rw [node_eq]
  refine change_words hw ?_
  intro j hj
  change j < 10 at hj
  interval_cases j <;> simp

theorem heap_block (cap : 17+n.depth ≤ 40) (l : Fin 25) :
    nativeBlock p hp n g i (slot (nodeStart p)) l =
      Reduction.Sets.treeBlock (Bridge.Sets.heapWire p n.val g i.val) 0 l := by
  have lo : trCount p < nodeStart p ∧ ballStart p < nodeStart p ∧ leafStart p ≤ nodeStart p := by
    delta nodeStart leafStart ballStart; omega
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,
    Nat.not_lt.mpr lo.1.le,ne_of_gt lo.1,Nat.not_lt.mpr lo.2.1.le,ne_of_gt lo.2.1,
    Nat.not_lt.mpr lo.2.2,lt_self_iff_false,Bridge.Sets.heapWire]
  by_cases root : i.val = 0
  · simp only [root,ite_true,(root_words p hp n g cap).block 0 (Nat.zero_le _),treeValue]
    generalize readWord n g = w
    generalize Verifier.Sets.Data.stem (variant p hp) = s
    generalize l.val = j
    by_cases hj : j < 17
    · interval_cases j <;> simp
    · rw [ite_eq_left (by omega : j ≥ 17),ite_eq_right hj]
  · simp only [root,ite_false,(node_words p hp n g i).block 0 (Nat.zero_le _),treeValue,childWord]
    generalize readWord n g = w
    generalize Verifier.Sets.Data.stem (variant p hp) = s
    generalize l.val = j
    by_cases hj : j < 17
    · interval_cases j <;> simp
    · rw [ite_eq_left (by omega : j ≥ 17),ite_eq_right hj]

end MldsaGkr.Proof.Keccak.SetsLinear
