import InnerProver.Sponge.Store

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.StatementTree Bridge.StatementHeap Values

def peek (r : Nat → UInt64) (k : Nat) := byteLE (r (k/8)) (k%8)

theorem peek_at (r : Nat → UInt64) (b l j : Nat) (hj : j < 8) :
    peek r (8*b+(8*l+j)) = byteLE (r (b+l)) j := by
  rw [peek,show (8*b+(8*l+j))/8=b+l by omega,show (8*b+(8*l+j))%8=j by omega]

private theorem byte_or (x y : UInt64) (j : Nat) (h : j < 8) :
    byteLE (x ||| y) j = byteLE x j ||| byteLE y j := by
  rw [byte_octet _ _ h, byte_octet _ _ h, byte_octet _ _ h]
  apply UInt8.toBitVec_inj.mp
  simp [Bridge.StatementLeaf.octet, BitVec.extractLsb'_or]

private theorem byte_shift (x : UInt8) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    byteLE (x.toUInt64 <<< (8*k).toUInt64) j = if k = j then x else 0 := by
  let f (i : Nat) := if k = i then x else 0
  have eq : packLE f = x.toUInt64 <<< (8*k).toUInt64 := by
    have rg : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
    unfold f
    interval_cases k <;> simp [packLE,rg]
  rw [← eq,byte_pack _ _ hj]

theorem put_size (w : Words) (base : Nat) (a : Wire) :
    (putBytes w base a).size = w.size := by
  simp only [putBytes,Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  apply loop 0 w (fun _ v => v.size = w.size) rfl
  intros; simp_all

theorem put_read (w : Words) (base : Nat) (a : Wire) (k : Nat) (hk : k/8 < w.size) :
    peek (rd (putBytes w base a)) k = peek (rd w) k |||
      (if 8*(base/64) ≤ k ∧ k < 8*(base/64)+a.size then a[k-8*(base/64)]! else 0) := by
  let u := base/64
  let P (i : Nat) (v : Words) := v.size = w.size ∧ peek (rd v) k = peek (rd w) k |||
    (if 8*u ≤ k ∧ k < 8*u+i then a[k-8*u]! else 0)
  suffices P a.size (putBytes w base a) from this.2
  have length (m : Nat) : ([:m] : Std.Legacy.Range).size = m := by simp
  simp only [putBytes,Std.Legacy.Range.forIn_eq_forIn_range', length, List.forIn_pure_yield_eq_foldl]
  apply loop (n:=a.size) 0 w P
  · simp [P, show ¬ (8*u ≤ k ∧ k < 8*u) by omega]
  intro i v h
  refine ⟨by simp [h.1],?_⟩
  simp only [peek,rd,Array.set!_eq_setIfInBounds,Nat.zero_add]
  rw [set_read _ _ _ _ (by rw [h.1]; exact hk)]
  have prev := h.2
  unfold peek rd at prev
  split
  · next eq =>
    rw [eq,byte_or _ _ _ (by omega),prev,byte_shift _ _ _ (by omega) (by omega)]
    change u+i.val/8 = k/8 at eq
    by_cases same : i.val%8 = k%8
    · simp [same, show k-8*u=i.val by omega, show 8*u ≤ k by omega,
        show ¬ k < 8*u+i.val by omega, show k < 8*u+(i.val+1) by omega]
    · simp [same, show k < 8*u+(i.val+1) ↔ k < 8*u+i.val by omega]
  · next ne =>
    change u+i.val/8 ≠ k/8 at ne
    simp only [prev,show k < 8*u+(i.val+1) ↔ k < 8*u+i.val by omega]

theorem rd_put_low (w : Words) (base : Nat) (a : Wire) (j : Nat) (h : j < base/64) :
    rd (putBytes w base a) j = rd w j := by
  simp only [rd,putBytes,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  apply loop 0 w (fun _ v => v[j]! = w[j]!) rfl
  intro i v prev
  rw [Array.getElem!_set!_ne _ _ _ _ (by omega), prev]

def fields (w : Words) (x : Signed) (d : Wire) :=
  let v := putBytes w Bridge.Records.Field.pk.base x.pk.toArray
  let v := putBytes v Bridge.Records.Field.msg.base x.msg.toArray
  let v := putBytes v Bridge.Records.Field.sig.base x.sig.toArray
  let v := putBytes v 1783296 (#[0,0] ++ x.msg.toArray)
  putBytes v 1318912 d

theorem fields_size (w : Words) (x : Signed) (d : Wire) : (fields w x d).size = w.size := by
  simp only [fields,put_size]

theorem fields_low (w : Words) (x : Signed) (d : Wire) (j : Nat) (hj : j < 8192) :
    rd (fields w x d) j = rd w j := by
  simp only [fields,Bridge.Records.Field.base]
  repeat rw [rd_put_low _ _ _ j (by omega)]

structure Raw (r : Nat → UInt64) (x : Signed) (d : Wire) : Prop where
  pk : ∀ k < 1312, peek r (8*12032+k) = x.pk.toArray[k]!
  msg : ∀ k < 32, peek r (8*37440+k) = x.msg.toArray[k]!
  sig : ∀ k < 32, peek r (8*8192+k) = x.sig.toArray[k]!
  prefixBytes : ∀ k < 40, peek r (8*27864+k) = if k < 34 then (#[0,0] ++ x.msg.toArray)[k]! else 0
  digits : ∀ k < 768, peek r (8*20608+k) = d[k]!

def Reserved (j : Nat) :=
  j < 8196 ∨ 12032 ≤ j ∧ j < 12196 ∨ 37440 ≤ j ∧ j < 37444 ∨
  27864 ≤ j ∧ j < 27869 ∨ 20608 ≤ j ∧ j < 20704

theorem fields_raw {w : Words} (hw : w.size = 43026)
    (zero : ∀ j, 8192 ≤ j → j < 43026 → rd w j = 0)
    (x : Signed) (d : Wire) (hd : d.size = 768) {r : Nat → UInt64}
    (agree : ∀ j, 8192 ≤ j → Reserved j → r j = rd (fields w x d) j) : Raw r x d := by
  have byte (k : Nat) (h : Reserved (k/8)) (lo : 8192 ≤ k/8) :
      peek r k =
       (((((if 96256 ≤ k ∧ k < 97568 then x.pk.toArray[k-96256]! else 0) |||
          (if 299520 ≤ k ∧ k < 299552 then x.msg.toArray[k-299520]! else 0)) |||
          (if 65536 ≤ k ∧ k < 67956 then x.sig.toArray[k-65536]! else 0)) |||
          (if 222912 ≤ k ∧ k < 222946 then (#[0,0] ++ x.msg.toArray)[k-222912]! else 0)) |||
          (if 164864 ≤ k ∧ k < 165632 then d[k-164864]! else 0)) := by
    have hi : k/8 < 43026 := by unfold Reserved at h; omega
    rw [peek,agree _ lo h,← peek,fields]
    simp only [Bridge.Records.Field.base]
    repeat rw [put_read _ _ _ k (by simp only [put_size,hw];exact hi)]
    rw [peek,zero _ lo hi]
    simp only [Vector.size_toArray,hd,Array.size_append,show (#[0,0] : Wire).size = 2 by rfl,
      Nat.reduceDiv,Nat.reduceMul,Nat.reduceAdd,byteLE,UInt64.zero_shiftRight,show (0:UInt64).toUInt8 = 0 from rfl,UInt8.zero_or]
  constructor <;> intro k hk <;>
    rw [byte _ (by unfold Reserved; omega) (by omega)] <;>
    simp (disch := omega) only [Nat.reduceMul,Nat.add_sub_cancel_left,ite_eq_left,ite_eq_right,
      UInt8.zero_or,UInt8.or_zero]
  split_ifs <;> first | rfl | omega

end MldsaGkr.Prover.Sponge
