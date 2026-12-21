import MldsaGkr.Bridge.Sets.Graphs
import MldsaGkr.Bridge.InnerRelation.Terminals
import MldsaGkr.Reduction.SelectionHandoff

namespace MldsaGkr.Reduction.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Bridge.Sets Lattice.Parametric
open Rows.Parametric (Wide zeroProduct zeroTransform product_fill sizes)
open Bridge.InnerRelation (Prescribed)
open Bridge.Gadget (maskedEval masked_terminals orderIndex)

def members (f : Fin 3) := if f = 0 then 16 else if f = 1 then 8 else 1

variable (p : Params) (v : View)

def member (f : Fin 3) (i : Nat) : Option (Member p) :=
  if f = 0 then
    if h : i < p.l then some (z p ⟨i,h⟩)
    else if h : i < p.l+p.k then some ⟨i+p.k,by omega⟩ else none
  else if f = 1 then
    if h : i < p.k then some (w p ⟨i,h⟩) else none
  else if i = 0 then some (c p) else none

def butterflyRow (f : Fin 3) (i : Fin (members f)) (s : Fin 1024) :=
  match member p f i.val with
  | none => zeroTransform
  | some m => bf p v m ⟨s.val/128, by omega⟩ ⟨s.val%128, by omega⟩

def pointwiseRow (a : Fin 2048) :=
  if h : a.val/256 < p.k then pw p v ⟨_,h⟩ ⟨a.val%256,by omega⟩
  else zeroProduct p ⟨bitValue (quotient p v a.val) 26, bitValue_lt ..⟩

-- Terminal constraints on the four allocated families, including missing members.
structure Terminals : Prop where
  butterflies : ∀ f i s, Prescribed 74 128 (maskedEval s (butterflyRow p v f i s))
  pointwise : ∀ a, Prescribed 51 64 (evaluate p (pointwiseRow p v a))

theorem selector_order (i : Nat) (h : Fin 8) (j : Fin 128) :
    let r := 1024*i + 128*h.val + j.val
    r/1024 = i ∧ r/128%8 = h.val ∧ r%128 = j.val ∧
    orderIndex ⟨r%1024,by omega⟩ = orderIndex (slot h j) ∧
    ∀ u, maskedEval ⟨r%1024,by omega⟩ u = _root_.Gadget.Netlist.Butterfly.eval false (slot h j) u := by
  dsimp only
  have e : (⟨(1024*i+128*h.val+j.val)%1024, by omega⟩ : Fin 1024) = slot h j := by
    apply Fin.ext
    unfold slot
    dsimp only
    omega
  rw [e]
  exact ⟨by omega,by omega,by omega,rfl,masked_terminals _⟩

variable {p v}

theorem member_covered (hp : Wide p) (m : Member p) :
    ∃ f, ∃ i : Fin (members f), member p f i.val = some m := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := sizes p hp
  by_cases a : m.val < p.l
  · exact ⟨0,⟨m.val,by change m.val < 16; omega⟩,by simp [member,a,z]⟩
  by_cases b : m.val < p.l+p.k
  · have h : m.val-p.l < p.k := by omega
    refine ⟨1,⟨m.val-p.l,by change m.val-p.l < 8; omega⟩,?_⟩
    simp [member,h,w,Nat.add_sub_of_le (Nat.le_of_not_gt a)]
  by_cases d : m.val < p.l+2*p.k
  · have lo : ¬m.val-p.k < p.l := by omega
    have hi : m.val-p.k < p.l+p.k := by omega
    refine ⟨0,⟨m.val-p.k,by change m.val-p.k < 16; omega⟩,?_⟩
    simp [member,lo,hi,Nat.sub_add_cancel (show p.k ≤ m.val by omega)]
  · refine ⟨2,⟨0,by decide⟩,?_⟩
    have he : c p = m := Fin.ext (by change p.l+2*p.k = m.val; have := m.isLt; omega)
    simp [member,he]

private theorem all_live {xs : List Bool} {a b : Nat} (h : Prescribed a b xs)
    (len : xs.length = a) (le : a ≤ b) : xs.all id = true := by
  rw [List.all_eq_true,List.forall_mem_iff_getElem]
  intro j hj
  have lt := hj.trans_le len.le
  simpa only [getElem?_pos xs j hj,Option.getD_some,decide_eq_true lt,id_eq] using
    h ⟨j,lt.trans_le le⟩

theorem graphs (hp : Wide p) (terms : Terminals p v) : Graphs p v := by
  have pass (a : Fin 2048) : (evaluate p (pointwiseRow p v a)).all id = true := by
    apply all_live (terms.pointwise a) _ (by decide)
    rcases hp with rfl|rfl
    · change (_root_.Gadget.Netlist.Pointwise65.eval _).length = 51
      unfold _root_.Gadget.Netlist.Pointwise65.eval _root_.Gadget.Netlist.Circuit.eval
      rw [List.length_map]
      rfl
    · change (_root_.Gadget.Netlist.Pointwise87.eval _).length = 51
      unfold _root_.Gadget.Netlist.Pointwise87.eval _root_.Gadget.Netlist.Circuit.eval
      rw [List.length_map]
      rfl
  constructor
  · intro m h j
    obtain ⟨f,i,hi⟩ := member_covered hp m
    have hit := terms.butterflies f i (slot h j)
    rw [masked_terminals,butterflyRow,hi] at hit
    have he : (⟨(slot h j).val/128,by omega⟩ : Fin 8) = h := Fin.ext (by simp [slot]; omega)
    have je : (⟨(slot h j).val%128,by omega⟩ : Fin 128) = j := Fin.ext (by simp [slot])
    simp only [he,je] at hit
    apply all_live hit _ (by decide)
    unfold _root_.Gadget.Netlist.Butterfly.eval _root_.Gadget.Netlist.Circuit.eval
    rw [List.length_map]
    rfl
  · intro r f
    have hk := (allocation hp).2.2.2
    have e := pass ⟨256*r.val+f.val,by omega⟩
    simp only [pointwiseRow, dite_eq_left (show (256*r.val+f.val)/256 < p.k by omega)] at e
    have a : (⟨(256*r.val+f.val)/256,by omega⟩ : Fin p.k) = r := Fin.ext (by dsimp; omega)
    have b : (⟨(256*r.val+f.val)%256,by omega⟩ : Fin 256) = f := Fin.ext (by dsimp; omega)
    rwa [a,b] at e
  · intro a lo hi
    have e := pass ⟨a,hi⟩
    simp only [pointwiseRow,dite_eq_right (show ¬a/256 < p.k by omega)] at e
    exact ((product_fill p hp _ (evaluate p) (certificate p hp)).1).mp e

end MldsaGkr.Reduction.Sets
