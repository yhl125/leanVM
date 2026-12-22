import InnerProver.Pack.Gadgets
import MldsaGkr.Reduction.ProductShift.Physical

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open InnerRelation
open _root_.Gadget.Netlist

theorem prescribed {live width : Nat} {xs : List Bool} (ok : xs.all id = true)
    (len : xs.length = live) : Prescribed live width xs := by
  intro c
  by_cases hc : c.val < live
  · have lt : c.val < xs.length := by omega
    rw [getElem?_pos xs c.val lt,Option.getD_some,decide_eq_true hc]
    exact List.all_eq_true.mp ok _ (List.getElem_mem lt)
  · rw [getElem?_neg xs c.val (by omega),decide_eq_false hc]; rfl

theorem family (f : Fin 3) (t : Fin (members f)) :
    Bridge.Gadget.familyMember (PhysicalGadgets.member f t.val) = (f,t.val) := by
  revert f
  decide

def Realized {m : Nat} (g : Records.Stack (2^m)) := ∀ i, ∃ x p d, Layout g i x p d

namespace Realized

variable {m : Nat} {g : Records.Stack (2^m)}

theorem bf (h : Realized g) : BFTables g := by
  intro f t θ i
  obtain ⟨_,_,_,a⟩ := h i
  let s : Fin 8 := ⟨θ.val/128,by omega⟩
  let j : Fin 128 := ⟨θ.val%128,by omega⟩
  let u := PhysicalGadgets.member f t.val
  have eq : Bridge.Gadget.slot s j = θ :=
    Fin.ext (show 128*(θ.val/128)+θ.val%128 = θ.val by omega)
  have e := a.butterfly u s j
  rw [Bridge.Gadget.bfInstance,show Bridge.Gadget.familyMember u = (f,t.val) from family f t,eq] at e
  rw [Bridge.Gadget.masked_terminals]
  apply prescribed e
  unfold _root_.Gadget.Netlist.Butterfly.eval _root_.Gadget.Netlist.Circuit.eval
  rw [List.length_map]
  rfl

theorem pw (h : Realized g) : PWTable g := by
  intro a i
  obtain ⟨_,_,_,l⟩ := h i
  let r : Fin 4 := ⟨a.val/256,by omega⟩
  let f : Fin 256 := ⟨a.val%256,by omega⟩
  have eq : MldsaGkr.Lattice.rowAddr r f = a :=
    Fin.ext (show a.val%256+256*(a.val/256) = a.val by omega)
  have e := l.product r f
  rw [Bridge.Gadget.pwInstance,eq] at e
  apply prescribed e
  unfold _root_.Gadget.Netlist.Pointwise.eval _root_.Gadget.Netlist.Circuit.eval
  rw [List.length_map]
  rfl

theorem cubes (h : Realized g) (i t) : CubeRows g i t := by
  obtain ⟨_,_,_,l⟩ := h i
  exact l.cube t

theorem pins (h : Realized g) (i f) : Equations g i f := by
  obtain ⟨_,_,_,l⟩ := h i
  exact l.pins f

theorem tags (h : Realized g) : Reduction.ProductShift.TaggedEqual g := by
  have same (a b : PhysicalProducts.Table) (e : ∀ i, events g i a = events g i b) :
      PhysicalProducts.words g a = PhysicalProducts.words g b :=
    congrArg (fun t => (↑((List.finRange (2^m)).flatMap t) : Multiset (BitVec 64)))
      (funext (fun i => e i))
  refine ⟨same _ _ ?_,same _ _ ?_,same _ _ ?_⟩
  · intro i; obtain ⟨_,_,_,l⟩ := h i; exact l.matrix_events
  · intro i; obtain ⟨_,_,_,l⟩ := h i; exact l.ball_events
  · intro i; obtain ⟨_,_,_,l⟩ := h i; exact l.hint_events

end Realized

end MldsaGkr.Prover.Pack
