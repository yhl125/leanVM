import MldsaGkr.Reduction.RowConstraints.Joint
import MldsaGkr.Reduction.RowConstraints.Rounds
import MldsaGkr.Verifier.Rows
import LeanVM.Protocol.EndToEnd.Front.BusSpec

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge.ConstraintWiring

deriving instance BEq, ReflBEq, LawfulBEq, DecidableEq for RowConstraints.Form

private def index (t : ConstraintTable) (i : Nat) : Nat ⊕ Nat :=
  if i < (tableData t).columns then .inl i else .inr (i - (tableData t).columns)

private def affine (t : ConstraintTable) (f : Verifier.Form) : RowConstraints.Form :=
  .affine f.1 (f.2.map (index t)).toFinset

def rowForms (t : ConstraintTable) : List RowConstraints.Form :=
  let data := tableData t
  data.gates.map (fun (j,a,b) => .plus (.affine false {.inl j}) (.times (affine t a) (affine t b))) ++
    data.zeros.map (affine t) ++ data.products.map (fun (a,b) => .times (affine t a) (affine t b))

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

local instance : XorOp RowConstraints.Form := ⟨RowConstraints.Form.add⟩
local instance : AndOp RowConstraints.Form := ⟨RowConstraints.Form.mul⟩
local instance : Complement RowConstraints.Form := ⟨fun w => (RowConstraints.Form.affine true ∅).add w⟩

private def compiled (t : ConstraintTable) :=
  let c := fun i => RowConstraints.Form.affine false {.inl i}
  let u := fun i => RowConstraints.Form.affine false {.inr i}
  (((template t c u).residuals (MldsaGkr.Rows.wires c t.primary t.gates)).getD ([], [])).1

private theorem compiled_eq (t : ConstraintTable) : compiled t = (RowConstraints.entries t).map RowConstraints.Wire.form := by
  cases t <;> decide +kernel

/-- The executable gate, zero and product lists are the ordered residuals of the constraint table. -/
theorem rowForms_eq (t : ConstraintTable) : rowForms t = (RowConstraints.entries t).map RowConstraints.Wire.form := by
  rw [← compiled_eq]
  apply eq_of_beq
  cases t <;> decide +kernel

open LeanVM.Parameters LeanVM.Protocol.Verifier

def columnValues (cols pub : List E) : Nat ⊕ Nat → E :=
  Sum.elim (cols.getD · 0) (pub.getD · 0)

private theorem index_value (t : ConstraintTable) (cols pub : List E)
    (hc : cols.length = (tableData t).columns) (i : Nat) :
    columnValues cols pub (index t i) = (cols ++ pub).getD i 0 := by
  by_cases h : i < cols.length
  · simp [index, ←hc, h, columnValues, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [index, ←hc, h, columnValues, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_not_gt h)]

private def noRepeat (t : ConstraintTable) (f : Verifier.Form) := (f.2.map (index t)).Nodup

private theorem affine_value (t : ConstraintTable) (cols pub : List E)
    (hc : cols.length = (tableData t).columns) (f : Verifier.Form) (hf : noRepeat t f) :
    (affine t f).value (columnValues cols pub) = formEval f ((cols ++ pub).getD · 0) := by
  rw [affine, RowConstraints.Form.value, List.sum_toFinset _ hf, formEval, LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,
    List.map_map]
  simp [Function.comp_def, index_value t cols pub hc]

private theorem tap_lists (t : ConstraintTable) :
    (∀ g ∈ (tableData t).gates, noRepeat t g.2.1 ∧ noRepeat t g.2.2) ∧
    (∀ f ∈ (tableData t).zeros, noRepeat t f) ∧
    (∀ g ∈ (tableData t).products, noRepeat t g.1 ∧ noRepeat t g.2) := by
  unfold noRepeat
  cases t <;> decide +kernel

scoped macro "programConstraints" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.constraints))

set_option maxHeartbeats 500000 in
/-- The actual scalar constraint checks evaluate the constraint table's forms on the prover and public columns. -/
theorem constraints_eq (t : ConstraintTable) (cols pub : List E) (hc : cols.length = (tableData t).columns) :
    programConstraints (tableData t) cols pub =
      (RowConstraints.entries t).map (fun w => w.form.value (columnValues cols pub)) := by
  have eq := congrArg (List.map (RowConstraints.Form.value (columnValues cols pub))) (rowForms_eq t)
  rw [List.map_map] at eq
  change _ = List.map ((RowConstraints.Form.value (columnValues cols pub)) ∘ RowConstraints.Wire.form) _
  rw [←eq]
  let ev := fun f => formEval f ((cols ++ pub).getD · 0)
  change ((tableData t).gates.map (fun (c,a,b) => cols.getD c 0 + ev a * ev b) ++
    (tableData t).zeros.map ev ++ (tableData t).products.map (fun (a,b) => ev a * ev b)) = _
  simp only [rowForms, List.map_append, List.map_map]
  apply congrArg₂ List.append
  · apply congrArg₂ List.append
    · apply List.map_congr_left
      rintro ⟨j,a,b⟩ hm
      obtain ⟨ha,hb⟩ := (tap_lists t).1 _ hm
      change cols.getD j 0 + ev a * ev b = ((if false then 1 else 0) +
        ∑ i ∈ ({Sum.inl j} : Finset (Nat ⊕ Nat)), columnValues cols pub i) +
        (affine t a).value _ * (affine t b).value _
      rw [affine_value t cols pub hc a ha, affine_value t cols pub hc b hb]
      simp [columnValues, ev]
    · apply List.map_congr_left
      intro f hm
      exact (affine_value t cols pub hc f ((tap_lists t).2.1 f hm)).symm
  · apply List.map_congr_left
    rintro ⟨a,b⟩ hm
    obtain ⟨ha,hb⟩ := (tap_lists t).2.2 _ hm
    change ev a * ev b = (affine t a).value _ * (affine t b).value _
    rw [affine_value t cols pub hc a ha, affine_value t cols pub hc b hb]

private def leafGate (t : ConstraintTable) : Verifier.Form :=
  match t with
  | .xa => portForm t "em" 0 | .sc => portForm t "eff" 0
  | .hd => portForm t "active" 0 | .rd => portForm t "h" 0
  | _ => (true, [])

private def wordForms (t : ConstraintTable) (name : String) (width shift : Nat) :=
  (List.range width).map fun i => (shift+i, portForm t name i)

private def leafForms (t : ConstraintTable) :=
  match t with
  | .xa => wordForms t "v" 23 0 ++ wordForms t "ord" 8 23
  | .sc => wordForms t "y" 8 0 ++ wordForms t "n" 6 23
  | .hd => wordForms t "y" 8 0 ++ wordForms t "poly" 2 23
  | .ah => wordForms t "v" 23 0 | .sj => wordForms t "J" 8 0 | _ => []

theorem leafForms_eq (t : ConstraintTable) :
    affine t (leafGate t) = (RowConstraints.gate t).form ∧
    (leafForms t).map (fun (i,f) => (i,affine t f)) =
      (RowConstraints.privateParts t).map (fun (i,w) => (i,w.form)) := by
  constructor <;> apply eq_of_beq <;> cases t <;> decide +kernel

private theorem leaf_ports (t : ConstraintTable) :
    (noRepeat t (leafGate t) ∧ ∀ i ∈ (leafGate t).2, i < (tableData t).columns) ∧
    ∀ q ∈ leafForms t, noRepeat t q.2 ∧ ∀ i ∈ q.2.2, i < (tableData t).columns := by
  unfold noRepeat
  cases t <;> decide +kernel

set_option maxHeartbeats 350000

private theorem port_value (t : ConstraintTable) (cols pub : List E) (hc : cols.length = (tableData t).columns)
    (f : Verifier.Form) (ok : noRepeat t f ∧ ∀ i ∈ f.2, i < (tableData t).columns) :
    (affine t f).value (columnValues cols pub) = formEval f (cols.getD · 0) := by
  rw [affine_value t cols pub hc f ok.1]
  unfold formEval
  apply congrArg (fun xs => (if f.1 then 1 else 0) + sumE xs)
  apply List.map_congr_left
  intro i hi
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (hc.symm ▸ ok.2 i hi)]

scoped macro "programLeaf" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.rowLeaf))

local macro "unfoldProgramLeaf" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.rowLeaf)
  `(tactic| unfold $id:ident)

private def packedPorts (t : ConstraintTable) (cols : List E) :=
  ((leafForms t).map fun (i,f) => eOfNat (2^i) * formEval f (cols.getD · 0)).sum

private theorem leaf_scalar (t : ConstraintTable) (ht : t ∈ RowConstraints.sources) (cols pub : List E) (pos β : E) :
    programLeaf t cols pub pos β = 1 + pub.getD (pub.length-2) 0 * formEval (leafGate t) (cols.getD · 0) *
      (1 + β + pub.getD (pub.length-1) 0 + packedPorts t cols + pos) := by
  have ht' : t = .xa ∨ t = .sc ∨ t = .hd ∨ t = .ah ∨ t = .sj ∨ t = .rd := by
    simpa [RowConstraints.sources] using ht
  unfoldProgramLeaf
  rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [packedPorts, leafForms, leafGate, wordForms, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, List.map_nil, List.sum_nil,
      LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]
  all_goals simp [formEval, LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]

/-- Only the row's own scalar inputs can occur in the leaf's selector and private word. -/
theorem leaf_gate_value (t : ConstraintTable) (cols pub : List E) (hc : cols.length = (tableData t).columns) :
    (RowConstraints.gate t).form.value (columnValues cols pub) = formEval (leafGate t) (cols.getD · 0) := by
  rw [← (leafForms_eq t).1]
  exact port_value _ _ _ hc _ (leaf_ports t).1


private def scalarInputs (cols pub : List E) (β pos : E) : RowConstraints.Inputs E := fun _ tap =>
  match tap with
  | .wire k => columnValues cols pub k
  | .mask => pub.getD (pub.length-2) 0
  | .tag => β + pub.getD (pub.length-1) 0 + pos

/-- The six PRODUCT leaves in the row constraints terminal use the constraint table selector and packed key. -/
theorem rowLeaf_eq (t : ConstraintTable) (ht : t ∈ RowConstraints.sources) (cols pub : List E)
    (hc : cols.length = (tableData t).columns) (β pos : E) :
    programLeaf t cols pub pos β =
      RowConstraints.body (fun i => eOfNat (2^i)) (scalarInputs cols pub β pos) (.leaf t) := by
  let eval := fun (q : Nat × RowConstraints.Form) => eOfNat (2^q.1) * q.2.value (columnValues cols pub)
  have pack : packedPorts t cols =
      ((RowConstraints.privateParts t).map (fun q => eval (q.1,q.2.form))).sum := by
    have forms := congrArg (List.map eval) (leafForms_eq t).2
    simp only [List.map_map, Function.comp_def] at forms
    rw [← forms]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,f⟩ hm
    change _ = eOfNat (2^i) * (affine t f).value _
    rw [port_value _ _ _ hc _ ((leaf_ports t).2 (i,f) hm)]
  rw [leaf_scalar _ ht, RowConstraints.body]
  change _ = 1 + pub.getD (pub.length-2) 0 * (RowConstraints.gate t).form.value (columnValues cols pub) *
    (1 + (β + pub.getD (pub.length-1) 0 + pos) +
      ∑ i : Fin (RowConstraints.privateParts t).length,
        eval ((RowConstraints.privateParts t)[i].1,(RowConstraints.privateParts t)[i].2.form))
  have finSum {A : Type} (xs : List A) (f : A → E) :
      (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ xs.get)).sum = _
    rw [←List.map_ofFn, List.ofFn_get]
  simp only [Fin.getElem_fin, ← List.get_eq_getElem]
  rw [finSum (RowConstraints.privateParts t) (fun q => eval (q.1,q.2.form)),
    ← pack, leaf_gate_value t cols pub hc]
  ring

end MldsaGkr.Proof.Protocol
