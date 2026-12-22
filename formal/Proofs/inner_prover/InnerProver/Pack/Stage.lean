import InnerProver.Pack.HintTags

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Lattice Records StageZero PhysicalGadgets

variable {m : Nat} {g : Stack (2^m)} {i : Fin (2^m)}
  {x : Signed} {p : Position} {d : Decoded}

def fieldBytes (x : Signed) : Field → Bytes
  | .pk => pk x
  | .sig => sig x
  | .msg => msg x

namespace Layout

theorem field (h : Layout g i x p d) (f : Field) :
    readField g i f = fieldBytes x f := by
  have len : (readField g i f).size = f.bytes := by
    simp [readField,ByteArray.size]
  apply bytesToBits_injective
  · rw [len]
    cases f <;> simp [fieldBytes,pk,sig,msg,Field.bytes,ByteArray.size]
  intro j hj
  rw [len] at hj
  have e : sourceBit g i f ⟨j,hj⟩ = MatrixRows.plane g i (f.base+j) := by
    have hw : (f.base+j)/64 < 65536 := by
      cases f <;> simp only [Field.base,Field.bytes] at * <;> omega
    simp [sourceBit,Records.address,MatrixRows.plane,MatrixRows.localWord,hw]
  rw [show (BytesToBits (readField g i f))[j]! = _ from raw_bits g i f ⟨j,hj⟩,e]
  cases f with
  | pk => exact h.pk_bit j hj
  | sig => exact h.sig_bit j hj
  | msg =>
    exact (h.area .msg hj (by decide)).trans (byte_bits x.msg.toArray j (by rw [Vector.size_toArray]; exact hj))

theorem zero_z (h : Layout g i x p d) (r : Fin 4) (f : Fin 256) :
    W g i (zMember r) 0 f = ((p.transforms[r.val]!.layers[0]!)[f.val]! : ℤ) := by
  obtain ⟨_,v⟩ := h.values
  have wire := (record_wiring (fun j => h.row .zd j) (fun j => h.row .rd j)
    h.response h.high h.message).1
  have dec : ResponseDecoded g i d.z :=
    zDecoded_of_sig (ctilde:=d.challenge) (h:=d.hints) (by rw [h.field]; exact v.fips.fields)
  refine (z_coefficient wire dec r f).trans ?_
  rw [show p.transforms[r.val]! = _ from v.bank.src.z r,trace_input]
  change _ = (((toRq (d.z.get r))[f.val]).val : ℤ)
  rw [toRq,Vector.getElem_map]; rfl

theorem zero_t (h : Layout g i x p d) (r : Fin 4) (f : Fin 256) :
    W g i (tMember r) 0 f = ((p.transforms[8+r.val]!.layers[0]!)[f.val]! : ℤ) := by
  obtain ⟨_,v⟩ := h.values
  have dec : pkDecode (readField g i .pk) = some (d.rho,d.t1) := by rw [h.field]; exact v.fips.key
  refine (t1_coefficient (stage_zero_gathers g i).2.1 dec r f).1.trans ?_
  rw [v.t_input r f,mul_comm]

theorem zero_w (h : Layout g i x p d) (r : Fin 4) (f : Fin 256) :
    W g i (wMember r) 0 f = ((p.transforms[4+r.val]!.layers[0]!)[f.val]! : ℤ) := by
  obtain ⟨_,v⟩ := h.values
  have eq := (cut_get p r f).2.1
  have lt : roundVal p (256*r.val+f.val) < q := by
    rw [eq,(v.rounding r f).1]; exact ZMod.val_lt _
  refine (rd_word (stage_zero_gathers g i).2.2.1 r f).trans ?_
  rw [← eq]
  apply congrArg Nat.cast
  unfold rdValue
  apply bit_of _ (lt_trans lt (show q < 2^23 by decide))
  intro b hb
  rw [plane_1024,rowAddr]
  dsimp only
  rw [Nat.add_comm f.val]
  have a := h.primary .rd (256*r.val+f.val) b (by change _ < 1024; omega) (by change _ < 48; omega)
  rw [rd_bits _ _ _ _ _ lt,rdColumns,ite_eq_left hb] at a
  exact a

theorem zero_c (h : Layout g i x p d) (f : Fin 256) :
    W g i 12 0 f = ((p.transforms[12]!.layers[0]!)[f.val]! : ℤ) := by
  obtain ⟨_,v⟩ := h.values
  have e : BallCells.current g i 39 f = Values.cell (p.cells[39]!.get f) := by
    have ec := (sb_fields v 39 f f.isLt).2.2.2
    have eq : coeff p 39 f.val = p.cells[39]!.get f := by
      unfold coeff
      rw [min_self,getElem!_pos p.cells[39]! f.val (show f.val < MLDSA.Spec.n from f.isLt)]; rfl
    rw [eq] at ec
    refine Eq.trans ?_ ec
    unfold BallCells.current BallCells.col
    simp only [show ¬11 < 11 by decide,show ¬12 < 11 by decide,ite_false]
    have a (b : Nat) (hb : b = 11 ∨ b = 12) := h.primary .sb (256*39+f.val) b
      (by change _ < 16384; omega) (by change _ < 13; omega)
    rw [← a 11 (.inl rfl),← a 12 (.inr rfl)]
    simp [columnOffset,Table.base,Table.height,← Nat.add_assoc]
  rw [v.c_input]
  refine (BallCells.challenge_word (stage_zero_gathers g i).2.2.2 f).trans ?_
  rw [e]

theorem stage0 (h : Layout g i x p d) (u : Fin 13) (f : Fin 256) :
    W g i u 0 f = ((p.transforms[u.val]!.layers[0]!)[f.val]! : ℤ) := by
  by_cases a : u.val < 4
  · exact h.zero_z ⟨u,a⟩ f
  by_cases b : u.val < 8
  · let r : Fin 4 := ⟨u.val-4,by omega⟩
    have eq : u = wMember r := Fin.ext (show u.val = 4+(u.val-4) by omega)
    rw [eq]; exact h.zero_w r f
  by_cases c : u.val < 12
  · let r : Fin 4 := ⟨u.val-8,by omega⟩
    have eq : u = tMember r := Fin.ext (show u.val = 8+(u.val-8) by omega)
    rw [eq]; exact h.zero_t r f
  rw [show u = 12 from Fin.ext (show u.val = 12 by omega)]
  exact h.zero_c f

end Layout

end MldsaGkr.Prover.Pack
