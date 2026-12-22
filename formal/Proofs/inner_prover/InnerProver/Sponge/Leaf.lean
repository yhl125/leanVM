import InnerProver.Sponge.Blocks

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge Bridge.StatementTree Bridge.PhysicalKeccak

theorem sigPrefix_get (x : Signed) (k : Nat) (hk : k < 32) :
    (record x).sigPrefix[k] = x.sig.toArray[k]! := by
  simp only [record,Vector.getElem_ofFn,Array.getElem!_eq_getD]; rfl

theorem signed_dummy : record padding = dummy := by
  have pre : (record padding).sigPrefix = dummy.sigPrefix := by
    apply Vector.ext
    intro i hi
    rw [sigPrefix_get,getElem!_pos _ _ (by rw [Vector.size_toArray]; omega)]
    simp only [padding, Vector.toArray_append, Array.getElem_append, Vector.size_toArray,hi,↓reduceDIte]
    rfl
  exact congrArg (fun p => Record.mk dummy.pk dummy.msg p) pre

def row {n : Nat} (b : Batch n) (i : Nat) := if h : i < n then b ⟨i,h⟩ else padding

def publicRows {n : Nat} (b : Batch n) := verifierRows (shape n) (fun i => record (b i))

theorem public_row {n : Nat} (b : Batch n) (i : Nat) :
    publicRows b i = record (row b i) := by
  change (if h : i < n then record (b ⟨i,h⟩) else dummy) = _
  unfold row
  split
  · rfl
  · exact signed_dummy.symm

theorem raw_field {n : Shape} {g : Records.Stack n.size} {i : Fin n.size}
    (f : Records.Field) {k : Nat} (hk : k < f.bytes) :
    (Records.readField g i f).data[k]! = peek (readWord n g i.val) (8*(f.base/64)+k) := by
  have hj : k%8 < 8 := Nat.mod_lt _ (by decide)
  have off : 8*(k/8)+k%8=k := by omega
  have h := StatementLeaf.raw_byte n (stack n g) i f (k/8) _ hj (by omega)
  rw [off,PhysicalStatement.stackBits_stackWord,← byte_octet _ _ hj] at h
  rw [h,peek,show (8*(f.base/64)+k)/8=f.base/64+k/8 by omega,
    show (8*(f.base/64)+k)%8=k%8 by omega]
  rfl

set_option maxRecDepth 8192 in
theorem decoded_eq {n : Shape} {g : Records.Stack n.size} {i : Fin n.size}
    {x : Signed} {d : Wire} (p : Raw (readWord n g i.val) x d) :
    decoded n g i = record x := by
  have pk : (decoded n g i).pk = x.pk := by
    apply Vector.toArray_inj.mp
    apply Values.array_eq (by rw [Vector.size_toArray,Vector.size_toArray])
    intro k hk
    rw [Vector.size_toArray] at hk
    exact (raw_field (i:=i) (g:=g) .pk hk).trans (p.pk k hk)
  have msg : (decoded n g i).msg = x.msg := by
    apply Vector.toArray_inj.mp
    apply Values.array_eq (by rw [Vector.size_toArray,Vector.size_toArray])
    intro k hk
    rw [Vector.size_toArray] at hk
    exact (raw_field (i:=i) (g:=g) .msg hk).trans (p.msg k hk)
  have sig : (decoded n g i).sigPrefix = (record x).sigPrefix := by
    apply Vector.ext
    intro k hk
    rw [sigPrefix_get]
    have len : 32 ≤ (Records.readField g i .sig).data.size := by
      rw [ByteArray.size_data,(Records.raw_lengths g i).2.2];decide
    have e := extract_get _ 32 k hk len
    rw [← ByteArray.data_extract,raw_field (i:=i) (g:=g) .sig (by change k < 2420;omega)] at e
    have eq := e.trans (p.sig k hk)
    rw [getElem!_pos _ _ (by rw [ByteArray.size_data,ByteArray.size_extract,
      (Records.raw_lengths g i).2.2]; omega)] at eq
    exact eq
  exact congrArg₃ (f:=Record.mk) pk msg sig

theorem leaf_data {n : Shape} {g : Records.Stack n.size} {i : Fin n.size}
    (cap : n.size ≤ 2^24) {x : Signed} {d : Wire} (p : Raw (readWord n g i.val) x d)
    {b : Nat} (hb : b < 11) (l : Nat) :
    chunk 20 (leaf (decide (i.val < n.val)) i.val (record x)) b l =
      StatementLeaf.block n (stack n g) i b l := by
  let a := StatementLeaf.input n (stack n g) i
  have eq : a = leaf (decide (i.val < n.val)) i.val (record x) := by
    simp only [a,StatementLeaf.input, PhysicalStatement.stackBits_stackWord,leaves,decodedRows,
      dite_eq_left i.isLt,decoded_eq p]
  have sz : a.size = 1392 := StatementLeaf.input_size ..
  have rateEq : rate 20 = 136 := rfl
  have len : blocks 20 a = 11 := by rw [blocks,sz,rateEq]
  rw [← StatementLeaf.block_data n cap _ i b l hb,← eq,chunk]
  by_cases hl : l < 17
  · rw [ite_eq_left hl,ite_eq_left ⟨by omega,hl⟩]
    apply StatementLeaf.pack_congr
    intro j hj
    rw [padded_byte (by rw [sz,len,rateEq];decide) (by rw [len,rateEq];omega),
      rateEq,len,Nat.mul_comm b,StatementLeaf.pad_byte a (StatementLeaf.pad_size a sz)
        (by omega) _ (by omega),show suffix 20 = 1 from rfl]
    split_ifs <;> first | rfl | omega
  · simp [hl,rateEq]

end MldsaGkr.Prover.Sponge
