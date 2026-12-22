import InnerProver.Pack.Traces

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MldsaGkr.Lattice PhysicalGadgets

variable {m : Nat} {g : Records.Stack (2^m)} {i : Fin (2^m)}
  {x : Signed} {p : Position} {d : Decoded}

namespace Layout

theorem matrix_cell (h : Layout g i x p d) (r j : Fin 4) (f : Fin 256) :
    MatrixRows.ahValue g i (matrixAddr r j f) = p.matrix[(4*r.val+j.val)*256+f.val]! := by
  let s : Fin 16 := ⟨4*r.val+j.val,by omega⟩
  unfold MatrixRows.ahValue matrixAddr
  dsimp only
  rw [Nat.add_comm f.val,Nat.mul_comm _ 256]
  exact h.ah_val s f f.isLt

theorem pointwise (h : Layout g i x p d) :
    MldsaGkr.Lattice.Pointwise (W g i) (fun a => (MatrixRows.ahValue g i a : ℤ)) (K g i) := by
  obtain ⟨_,v⟩ := h.values
  intro r f
  have done := (v.pointwise r f).2.2.2.2
  dsimp only [diff,dot] at done
  rw [sum4 (fun j => p.matrix[(4*r.val+j)*256+f.val]! * (p.transforms[j]!.layers[8]!)[f.val]!)] at done
  simp only [Nat.cast_sum,Nat.cast_mul] at done
  simp only [h.matrix_cell,h.layer,h.quotient,zMember,tMember,wMember]
  exact done

-- Reverse Bridge.Gadget.bf_binds and pw_binds using the physical port equalities.
theorem butterfly (h : Layout g i x p d) (u : Fin 13) (s : Fin 8) (j : Fin 128) :
    (_root_.Gadget.Netlist.Butterfly.eval false (Bridge.Gadget.slot s j)
      (bfRows g (Bridge.Gadget.bfInstance i u s j))).all id = true := by
  obtain ⟨one,a,b,ap,bp,k,plus,minus⟩ := bf_ports_of_stack g i u s j
  apply (_root_.Gadget.Netlist.Butterfly.accepts_iff _ _ _ one).mpr
  have tw : ((_root_.Gadget.Netlist.Butterfly.publicTwiddle false (Bridge.Gadget.slot s j)).z.val : ℤ) =
      twiddle s j := by unfold twiddle Bridge.Gadget.slot; congr 1
  have r := h.residuals u s j
  dsimp only at r
  simp only [_root_.Gadget.Netlist.Butterfly.mResidual,_root_.Gadget.M.residual,_root_.Gadget.Netlist.Butterfly.tResidual,
    _root_.Gadget.T.residual,Nat.cast_add,Nat.cast_mul,a,b,ap,bp,k,plus,minus,tw]
  rw [add_comm (W g i u s.castSucc (address s j false))]
  simpa only [q,_root_.Gadget.q] using r

theorem product (h : Layout g i x p d) (r : Fin 4) (f : Fin 256) :
    (_root_.Gadget.Netlist.Pointwise.eval (pwRows g (Bridge.Gadget.pwInstance i r f))).all id = true := by
  obtain ⟨one,a,z,c,t,y,k⟩ := pw_ports_of_stack g i r f
  apply (_root_.Gadget.Netlist.Pointwise.accepts_iff _ one).mpr
  simpa only [_root_.Gadget.Netlist.Pointwise.residual,_root_.Gadget.Pointwise.residual,_root_.Gadget.Pointwise.products,
    Nat.cast_sum,Nat.cast_mul,a,z,c,t,y,k,boundary,q,_root_.Gadget.q] using h.pointwise r f

end Layout

end MldsaGkr.Prover.Pack
