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

private theorem tag_words (real : Bool) (a : Nat) :
    Words (Bridge.Sets.leafTag p real ++ le32 a).toArray 2
      (fun j => if j = 0 then (Verifier.Sets.Data.stem (variant p hp) + 0x656c*2^48).toUInt64
        else ((if real then 0x722f6661 else 0x702f6661) + a*2^32 : Nat).toUInt64) := by
  let t := if real then 0x722f6661 else 0x702f6661
  have pair := pair_words t a (by dsimp [t]; split <;> decide)
  refine ⟨by simp,fun j hj k hk => ?_⟩
  rw [Vector.toArray_append,read_append _ _ _ (by simp; omega),Vector.size_toArray]
  interval_cases j
  · rw [ite_eq_left (by omega : 8*0+k < 12),ite_eq_left (rfl : (0 : Nat)=0)]
    rcases hp with rfl|rfl <;> cases real <;> interval_cases k <;> decide +kernel
  · refine Eq.trans ?_ (pair.atByte 0 (by decide) k hk)
    rw [Vector.toArray_append,read_append _ _ _ (by simp; omega),Vector.size_toArray]
    by_cases lt : k < 4
    · rw [ite_eq_left (by omega : 8*1+k < 12),ite_eq_left (by omega : 8*0+k < 4)]
      dsimp only [t]
      rcases hp with rfl|rfl <;> cases real <;> interval_cases k <;> decide +kernel
    · rw [ite_eq_right (by omega : ¬8*1+k < 12),ite_eq_right (by omega : ¬8*0+k < 4),
        show 8*1+k-12=8*0+k-4 by omega]

private theorem offsets (a c j : Nat) (tag idx : UInt64) (pk msg ct : Nat → UInt64) :
    (if j=0 then tag else if j=1 then idx else if j < 2+a then pk (j-2)
      else if j < 6+a then msg (j-2-a) else if j < 6+a+c then ct (j-6-a) else 0) =
    if j < 6+a+c then
      (if j < 6+a then
        (if j < 2+a then (if j < 2 then (if j=0 then tag else idx) else pk (j-2))
         else msg (j-(2+a)))
       else ct (j-(6+a)))
    else 0 := by
  rw [show j-2-a = j-(2+a) by omega,show j-6-a = j-(6+a) by omega]
  split_ifs <;> first | rfl | omega

theorem leaf_block (b : Nat) (hb : b < Bridge.Sets.leafCount p) (l : Fin 25) :
    nativeBlock p hp n g i (slot (leafStart p+b)) l =
      Reduction.Sets.treeBlock (Bridge.Sets.leaves p n.val (Bridge.Sets.rowsOf p n.val g) i.val) b l := by
  let x := position g i
  let pk := p.pkBytes/8
  let ct := p.challengeBytes/8
  have hb' : b ≤ (2+pk+4+ct)/17 := by
    have hc : Bridge.Sets.leafCount p = (2+pk+4+ct)/17+1 := by
      dsimp only [pk,ct]
      rcases hp with rfl|rfl <;> decide +kernel
    omega
  have e := ((((tag_words p hp (decide (i.val < n.val)) i.val).append
    (pk_full p hp x).words).append (msg_full p hp x).words).append (ct_full p hp x).words).block b hb' l
  have lo : trCount p < leafStart p+b ∧ ballStart p < leafStart p+b := by delta leafStart ballStart; omega
  have hi : leafStart p+b < nodeStart p := Nat.add_lt_add_left hb _
  have atLeaf : Bridge.Sets.leaves p n.val (Bridge.Sets.rowsOf p n.val g) i.val =
      (Bridge.Sets.leafTag p (decide (i.val < n.val)) ++ le32 i.val).toArray ++
      (Bridge.Sets.pk p x).data ++ (Bridge.Sets.message p x).data ++ (Bridge.Sets.ct p x).data := by
    rw [Bridge.Sets.leaves,Bridge.Sets.rowsOf,Bridge.Sets.view_at n.val g i]
    rfl
  rw [atLeaf,e]
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,
    Nat.not_lt.mpr lo.1.le,ne_of_gt lo.1,Nat.not_lt.mpr lo.2.le,ne_of_gt lo.2,
    Nat.not_lt.mpr (Nat.le_add_right (leafStart p) b),hi,ite_true,Nat.add_sub_cancel_left,
    read_at,treeValue,Nat.mul_comm b 17,decide_eq_true_eq]
  split <;> rename_i h
  · rw [ite_eq_right (by omega : ¬l.val < 17)]
  · rw [ite_eq_left (by omega : l.val < 17)]
    have eq : 2+p.pkBytes/8+4 = 6+p.pkBytes/8 := by omega
    rw [eq]
    apply congrArg (· ^^^ _)
    exact offsets (p.pkBytes/8) (p.challengeBytes/8) (17*b+l.val) _ _
      (fun j => x (base (variant p hp) 13/64+j))
      (fun j => x (base (variant p hp) 14/64+j))
      (fun j => x (base (variant p hp) 15/64+j))

end MldsaGkr.Proof.Keccak.SetsLinear
