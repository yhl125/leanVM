import MldsaGkr.Proof.Protocol.RowForms
import MldsaGkr.Verifier.Sets.Rows
import MldsaGkr.Reduction.Sets.Rows

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Profiles (Variant)
open MldsaGkr.Verifier (ConstraintTable formEval)
open Verifier.Sets
open MldsaGkr.Reduction
open Reduction.RowConstraints (Wire Item Inputs)
open Rows Rows.Parametric

namespace Row

def primary (p : Params) : ConstraintTable → Nat
  | .rd => 48 | .zd => 20 | .xa => 32 | .sc => 14 | .sj => 11 | .sb => 13
  | .hd => 8*p.k+16 | .he => 8*p.k | .ah => 23

def gates (p : Params) : ConstraintTable → Nat
  | .rd => 105 | .zd => Bridge.Sets.pickSet p 103 102 | .xa => 33 | .sc => rankWidth p
  | .sj | .ah => 0 | .sb => 11 | .hd => 16*p.k+1 | .he => Bridge.Sets.pickSet p 44 61

def template {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (p : Params) (t : ConstraintTable) (c u : Nat → B) : Circuit B :=
  let e := fun j => wires c (8*(j-1)) 8
  match t with
  | .rd => rounding c | .zd => response p c | .xa => MatrixAccept c | .sc => challenge p c
  | .sj => sampleIndex c | .ah => samplerOutput c | .sb => SparseBall c u
  | .hd => (hintWords p e (wires c (8*p.k) 8) (wires c (8*p.k+8) 8)
      (wires u 0 8) (u 8)).allocate (hintMask p)
  | .he => (endWords p e).allocate (endMask p)

variable (v : Variant)

def entries (t : ConstraintTable) : List Wire :=
  let p := params v
  let aux := wires Wire.col (primary p t) (gates p t)
  (((template p t Wire.col Wire.pub).residuals aux).getD ([], [])).1

def ports (t : ConstraintTable) :=
  ((template (params v) t Wire.col Wire.pub).read Wire.col (primary (params v) t)).2

def portAt (t : ConstraintTable) (name : String) (i : ℕ) := (port name (ports v t)).getD i Wire.zero

def gate (t : ConstraintTable) := match t with
  | .xa => portAt v t "em" 0 | .sc => portAt v t "eff" 0 | .hd => portAt v t "active" 0
  | .rd => portAt v t "h" 0 | _ => Wire.flip .zero

def wordParts (t : ConstraintTable) (name : String) (width start : ℕ) :=
  (List.range width).map fun i => (start+i, portAt v t name i)

def privateParts (t : ConstraintTable) := match t with
  | .xa => wordParts v t "v" 23 0 ++ wordParts v t "ord" 8 23
  | .sc => wordParts v t "y" 8 0 ++ wordParts v t "n" 6 23
  | .hd => wordParts v t "y" 8 0 ++ wordParts v t "poly" 3 23
  | .ah => wordParts v t "v" 23 0 | .sj => wordParts v t "J" 8 0 | _ => []

def body {R : Type*} [CommRing R] (basis : ℕ → R) (inputs : Inputs R) : Item → R
  | .row t w => w.form.value (fun i => inputs t (.wire i))
  | .leaf t =>
    let privateWord := ∑ i : Fin (privateParts v t).length,
      let q := (privateParts v t)[i]
      basis q.1 * q.2.form.value (fun k => inputs t (.wire k))
    1 + inputs t .mask * (gate v t).form.value (fun i => inputs t (.wire i)) * (1 + inputs t .tag + privateWord)

end Row

open Row
variable (v : Variant)

def index (t : ConstraintTable) (i : Nat) : Nat ⊕ Nat :=
  if i < (tableData v t).columns then .inl i else .inr (i - (tableData v t).columns)

def affine (t : ConstraintTable) (f : Verifier.Form) : RowConstraints.Form :=
  .affine f.1 (f.2.map (index v t)).toFinset

def rowForms (t : ConstraintTable) : List RowConstraints.Form :=
  let data := tableData v t
  data.gates.map (fun (j,a,b) => .plus (.affine false {.inl j}) (.times (affine v t a) (affine v t b))) ++
    data.zeros.map (affine v t) ++ data.products.map (fun (a,b) => .times (affine v t a) (affine v t b))

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private def compiled (t : ConstraintTable) :=
  letI : XorOp RowConstraints.Form := ⟨RowConstraints.Form.add⟩
  letI : AndOp RowConstraints.Form := ⟨RowConstraints.Form.mul⟩
  letI : Complement RowConstraints.Form := ⟨fun w => (RowConstraints.Form.affine true ∅).add w⟩
  let p := params v
  let c := fun i => RowConstraints.Form.affine false {.inl i}
  let u := fun i => RowConstraints.Form.affine false {.inr i}
  (((template p t c u).residuals (MldsaGkr.Rows.wires c (primary p t) (gates p t))).getD ([], [])).1

private theorem compiled_eq (t : ConstraintTable) : compiled v t = (Row.entries v t).map RowConstraints.Wire.form := by
  cases v <;> cases t <;> decide +kernel

/-- The executable gate, zero and product lists are the ordered residuals of the constraint table. -/
theorem rowForms_eq (t : ConstraintTable) : rowForms v t = (Row.entries v t).map RowConstraints.Wire.form := by
  rw [← compiled_eq v t]
  apply eq_of_beq
  cases v <;> cases t <;> decide +kernel

open LeanVM.Parameters LeanVM.Protocol.Verifier

private theorem index_value (t : ConstraintTable) (cols pub : List E)
    (hc : cols.length = (tableData v t).columns) (i : Nat) :
    columnValues cols pub (index v t i) = (cols ++ pub).getD i 0 := by
  by_cases h : i < cols.length
  · simp [index, ←hc, h, Protocol.columnValues, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [index, ←hc, h, Protocol.columnValues, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_not_gt h)]

def noRepeat (t : ConstraintTable) (f : Verifier.Form) := (f.2.map (index v t)).Nodup

private theorem affine_value (t : ConstraintTable) (cols pub : List E)
    (hc : cols.length = (tableData v t).columns) (f : Verifier.Form) (hf : noRepeat v t f) :
    (affine v t f).value (columnValues cols pub) = formEval f ((cols ++ pub).getD · 0) := by
  rw [affine, RowConstraints.Form.value, List.sum_toFinset _ hf, formEval, LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,
    List.map_map]
  simp [Function.comp_def, index_value v t cols pub hc]

private theorem tap_lists (t : ConstraintTable) :
    (∀ g ∈ (tableData v t).gates, noRepeat v t g.2.1 ∧ noRepeat v t g.2.2) ∧
    (∀ f ∈ (tableData v t).zeros, noRepeat v t f) ∧
    (∀ g ∈ (tableData v t).products, noRepeat v t g.1 ∧ noRepeat v t g.2) := by
  unfold noRepeat
  cases v <;> cases t <;> decide +kernel

set_option maxHeartbeats 500000 in
/-- The actual scalar constraint checks evaluate the constraint table's forms on the prover and public columns. -/
theorem constraints_eq (t : ConstraintTable) (cols pub : List E) (hc : cols.length = (tableData v t).columns) :
    constraints (tableData v t) cols pub =
      (Row.entries v t).map (fun w => w.form.value (columnValues cols pub)) := by
  have eq := congrArg (List.map (RowConstraints.Form.value (columnValues cols pub))) (rowForms_eq v t)
  rw [List.map_map] at eq
  change _ = List.map ((RowConstraints.Form.value (columnValues cols pub)) ∘ RowConstraints.Wire.form) _
  rw [←eq]
  let ev := fun f => formEval f ((cols ++ pub).getD · 0)
  change ((tableData v t).gates.map (fun (c,a,b) => cols.getD c 0 + ev a * ev b) ++
    (tableData v t).zeros.map ev ++ (tableData v t).products.map (fun (a,b) => ev a * ev b)) = _
  simp only [rowForms, List.map_append, List.map_map]
  apply congrArg₂ List.append
  · apply congrArg₂ List.append
    · apply List.map_congr_left
      rintro ⟨j,a,b⟩ hm
      obtain ⟨ha,hb⟩ := (tap_lists v t).1 _ hm
      change cols.getD j 0 + ev a * ev b = ((if false then 1 else 0) +
        ∑ i ∈ ({Sum.inl j} : Finset (Nat ⊕ Nat)), columnValues cols pub i) +
        (affine v t a).value _ * (affine v t b).value _
      rw [affine_value v t cols pub hc a ha, affine_value v t cols pub hc b hb]
      simp [Protocol.columnValues, ev]
    · apply List.map_congr_left
      intro f hm
      exact (affine_value v t cols pub hc f ((tap_lists v t).2.1 f hm)).symm
  · apply List.map_congr_left
    rintro ⟨a,b⟩ hm
    obtain ⟨ha,hb⟩ := (tap_lists v t).2.2 _ hm
    change ev a * ev b = (affine v t a).value _ * (affine v t b).value _
    rw [affine_value v t cols pub hc a ha, affine_value v t cols pub hc b hb]

private def leafGate (t : ConstraintTable) : Verifier.Form :=
  match t with
  | .xa => portForm v t "em" 0 | .sc => portForm v t "eff" 0
  | .hd => portForm v t "active" 0 | .rd => portForm v t "h" 0
  | _ => (true, [])

private def wordForms (t : ConstraintTable) (name : String) (width shift : Nat) :=
  (List.range width).map fun i => (shift+i, portForm v t name i)

private def leafForms (t : ConstraintTable) :=
  match t with
  | .xa => wordForms v t "v" 23 0 ++ wordForms v t "ord" 8 23
  | .sc => wordForms v t "y" 8 0 ++ wordForms v t "n" 6 23
  | .hd => wordForms v t "y" 8 0 ++ wordForms v t "poly" 3 23
  | .ah => wordForms v t "v" 23 0 | .sj => wordForms v t "J" 8 0 | _ => []

theorem leafForms_eq (t : ConstraintTable) :
    affine v t (leafGate v t) = (Row.gate v t).form ∧
    (leafForms v t).map (fun (i,f) => (i,affine v t f)) =
      (Row.privateParts v t).map (fun (i,w) => (i,w.form)) := by
  constructor <;> apply eq_of_beq <;> cases v <;> cases t <;> decide +kernel

private theorem leaf_ports (t : ConstraintTable) :
    (noRepeat v t (leafGate v t) ∧ ∀ i ∈ (leafGate v t).2, i < (tableData v t).columns) ∧
    ∀ q ∈ leafForms v t, noRepeat v t q.2 ∧ ∀ i ∈ q.2.2, i < (tableData v t).columns := by
  unfold noRepeat
  cases v <;> cases t <;> decide +kernel

set_option maxHeartbeats 350000

private theorem port_value (t : ConstraintTable) (cols pub : List E) (hc : cols.length = (tableData v t).columns)
    (f : Verifier.Form) (ok : noRepeat v t f ∧ ∀ i ∈ f.2, i < (tableData v t).columns) :
    (affine v t f).value (columnValues cols pub) = formEval f (cols.getD · 0) := by
  rw [affine_value v t cols pub hc f ok.1]
  unfold formEval
  apply congrArg (fun xs => (if f.1 then 1 else 0) + sumE xs)
  apply List.map_congr_left
  intro i hi
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (hc.symm ▸ ok.2 i hi)]

private def packedPorts (t : ConstraintTable) (cols : List E) :=
  ((leafForms v t).map fun (i,f) => eOfNat (2^i) * formEval f (cols.getD · 0)).sum

private theorem leaf_scalar (t : ConstraintTable) (ht : t ∈ sources) (cols pub : List E) (pos β : E) :
    rowLeaf v t cols pub pos β = 1 + pub.getD (pub.length-2) 0 * formEval (leafGate v t) (cols.getD · 0) *
      (1 + β + pub.getD (pub.length-1) 0 + packedPorts v t cols + pos) := by
  have ht' : t = .xa ∨ t = .sc ∨ t = .hd ∨ t = .ah ∨ t = .sj ∨ t = .rd := by
    delta sources at ht
    simpa using ht
  delta rowLeaf
  rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [packedPorts, leafForms, leafGate, wordForms, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, List.map_nil, List.sum_nil,
      LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]
  all_goals simp [formEval, LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]

/-- Only the row's own scalar inputs can occur in the leaf's selector and private word. -/
theorem leaf_gate_value (t : ConstraintTable) (cols pub : List E) (hc : cols.length = (tableData v t).columns) :
    (Row.gate v t).form.value (columnValues cols pub) = formEval (leafGate v t) (cols.getD · 0) := by
  rw [← (leafForms_eq v t).1]
  exact port_value v _ _ _ hc _ (leaf_ports v t).1


def scalarInputs (cols pub : List E) (β pos : E) : RowConstraints.Inputs E := fun _ tap =>
  match tap with
  | .wire k => columnValues cols pub k
  | .mask => pub.getD (pub.length-2) 0
  | .tag => β + pub.getD (pub.length-1) 0 + pos

/-- The six PRODUCT leaves in the row constraints terminal use the constraint table selector and packed key. -/
theorem rowLeaf_eq (t : ConstraintTable) (ht : t ∈ sources) (cols pub : List E)
    (hc : cols.length = (tableData v t).columns) (β pos : E) :
    rowLeaf v t cols pub pos β =
      Row.body v (fun i => eOfNat (2^i)) (scalarInputs cols pub β pos) (.leaf t) := by
  let eval := fun (q : Nat × RowConstraints.Form) => eOfNat (2^q.1) * q.2.value (columnValues cols pub)
  have pack : packedPorts v t cols =
      ((Row.privateParts v t).map (fun q => eval (q.1,q.2.form))).sum := by
    have forms := congrArg (List.map eval) (leafForms_eq v t).2
    simp only [List.map_map, Function.comp_def] at forms
    rw [← forms]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,f⟩ hm
    change _ = eOfNat (2^i) * (affine v t f).value _
    rw [port_value v _ _ _ hc _ ((leaf_ports v t).2 (i,f) hm)]
  rw [leaf_scalar v _ ht, Row.body]
  change _ = 1 + pub.getD (pub.length-2) 0 * (Row.gate v t).form.value (columnValues cols pub) *
    (1 + (β + pub.getD (pub.length-1) 0 + pos) +
      ∑ i : Fin (Row.privateParts v t).length,
        eval ((Row.privateParts v t)[i].1,(Row.privateParts v t)[i].2.form))
  have finSum {A : Type} (xs : List A) (f : A → E) :
      (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ xs.get)).sum = _
    rw [←List.map_ofFn, List.ofFn_get]
  simp only [Fin.getElem_fin, ← List.get_eq_getElem]
  rw [finSum (Row.privateParts v t) (fun q => eval (q.1,q.2.form)),
    ← pack, leaf_gate_value v t cols pub hc]
  ring

end MldsaGkr.Proof.Protocol.Physical
