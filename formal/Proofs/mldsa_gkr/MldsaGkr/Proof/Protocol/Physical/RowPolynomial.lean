import MldsaGkr.Proof.Protocol.Physical.RowGeometry

namespace MldsaGkr.Proof.Protocol.Physical.Row
open MldsaGkr.Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable tables)
open MldsaGkr.Verifier.Sets (params publicBit sources rho tableData)
open MldsaGkr.Bridge.Sets (Stack position)
open MldsaGkr.Reduction.TerminalDraw (Bits address)
open MldsaGkr.Reduction.Sumcheck MldsaGkr.Reduction.FixedProjection
open MldsaGkr.Reduction.RowConstraints (Wire Form Item Inputs Tap degree_product_coordinate
  degree_sum degree_interpolate_one degree_X_le roundDegree)
open Finset MvPolynomial
noncomputable section
open scoped Classical
set_option maxRecDepth 65536

variable (v : Variant)

def mask (t : ConstraintTable) (u : ℕ) : Bool :=
  let p := params v
  match t with
  | .xa => u/512 < p.k*p.l && u%512 < 336 | .sc => u < 264 | .hd => u < p.ω
  | .ah => u < p.k*p.l*256 | .sj => u < p.τ | .rd => u < p.k*256
  | _ => false

def tagWord (t : ConstraintTable) (u : ℕ) : ℕ :=
  let tag := 2^Verifier.Sets.Data.kindShift v
  match t with
  | .xa => tag + (u/512)*2^32
  | .sc => 2*tag
  | .hd => 3*tag
  | .ah => tag + (u/256)*2^32 + (u%256)*2^23
  | .sj => 2*tag + u*2^23
  | .rd => 3*tag + (u/256)*2^23 + u%256
  | _ => 0

set_option maxHeartbeats 8000000 in
theorem port_bounds (t : ConstraintTable) :
    (gate v t).form.bound ≤ 1 ∧ ∀ k ∈ privateParts v t, k.2.form.bound ≤ 1 := by
  have cert : decide ((gate v t).form.bound ≤ 1) &&
      (privateParts v t).all (fun k => decide (k.2.form.bound ≤ 1)) = true := by
    cases v <;> cases t <;> decide +kernel
  simpa using cert

theorem columns (t : ConstraintTable) :
    (tableData v t).columns = primary (params v) t + gates (params v) t := by
  cases v <;> cases t <;> rfl

def inRange (t : ConstraintTable) : Wire → Bool
  | .col i => i < primary (params v) t + gates (params v) t
  | .pub i => (t == .sb || t == .hd) && decide (i < 9)
  | .zero => true
  | .xor a b | .prod a b => inRange t a && inRange t b
  | .flip a => inRange t a

theorem read_columns (w : Wire) (t : ConstraintTable) (hw : inRange v t w = true)
    (c d u : ℕ → Bool) (h : ∀ k, k < (tableData v t).columns → c k = d k) :
    w.bit c u = w.bit d u := by
  induction w with
  | col k => exact h k (by rw [columns]; exact of_decide_eq_true hw)
  | zero | pub _ => rfl
  | xor a b ha hb | prod a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp hw
    simp only [Wire.bit, ha x, hb y]
  | flip a ha => simp only [Wire.bit, ha hw]

set_option maxHeartbeats 3000000
theorem leaf_inputs_in_range (t : ConstraintTable) :
    inRange v t (gate v t) && (privateParts v t).all (fun q => inRange v t q.2) = true := by
  cases v <;> cases t <;> decide +kernel

theorem entry_in_range (t : ConstraintTable) (w : Wire) (hw : w ∈ entries v t) : inRange v t w = true := by
  have ok : (entries v t).all (inRange v t) = true := by cases v <;> cases t <;> decide +kernel
  exact List.all_eq_true.mp ok w hw

theorem quadratic (t : ConstraintTable) (w : Wire) (hw : w ∈ entries v t) : w.form.bound ≤ 2 := by
  have ok : (entries v t).all (fun x => decide (x.form.bound ≤ 2)) = true := by
    cases v <;> cases t <;> decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp ok) w hw)

set_option genSizeOf false in
set_option genInjectivity false in
structure Prior (E : Type*) (p : ℕ) where
  embed : BitVec 64 → E
  beta : E
  leafRow : (t : ConstraintTable) → Fin (rho v t) → E
  leafPos : ConstraintTable → Fin p → E
  claimed : ConstraintTable → E

def priorPoint {E p} [Zero E] (pr : Prior v E p) (t : ConstraintTable) (i : Fin (dim v p)) : E :=
  if h : i.val < rho v t then pr.leafRow t ⟨_,h⟩ else
  if h : (layout v).rowLog ≤ i.val then pr.leafPos t ⟨i.val-(layout v).rowLog, by have := i.isLt; unfold dim at *; lia⟩ else 0

variable {E : Type*} [Field E] {p : ℕ}

def bitInput (g : Stack (2^p)) (b : Bits (dim v p)) (t : ConstraintTable) : ℕ ⊕ ℕ → Bool :=
  Sum.elim (fun k => if k < (tableData v t).columns then column v (position g (posIndex v b)) t (localRow v t b) k else false)
    (publicBit v t (localRow v t b))

def publicAt (pr : Prior v E p) (b : Bits (dim v p)) (t : ConstraintTable) : Tap → E
  | .wire (.inr k) => bitE (publicBit v t (localRow v t b) k)
  | .mask => bitE (mask v t (localRow v t b))
  | .tag => pr.beta + pr.embed (BitVec.ofNat 64 (tagWord v t (localRow v t b))) +
      ∑ j : Fin p, (if b (j.natAdd (layout v).rowLog) then pr.embed (BitVec.ofNat 64 (2^(40+j.val))) else 0)
  | .wire (.inl _) => 0

def committed (pr : Prior v E p) (g : Stack (2^p)) : Inputs (Poly v E p) := fun t tap =>
  interpolate id fun b => match tap with
    | .wire (.inl k) => bitE (bitInput v g b t (.inl k))
    | k => publicAt v pr b t k


def items := tables.flatMap (fun t => (entries v t).map (Item.row t)) ++ sources.map Item.leaf
def batchDegree := (layout v).equations + 6 - 1

theorem item_count : (items v).length = batchDegree v + 1 := by
  rw [items,List.length_append,List.length_flatMap,List.length_map]
  change (Verifier.tables.map (fun t => ((entries v t).map (Item.row t)).length)).sum + sources.length = _
  simp only [List.length_map]
  cases v <;> rfl

def item (j : Fin (batchDegree v+1)) := (items v)[j.val]'(by rw [item_count]; exact j.isLt)

theorem row_entry {t w} (h : Item.row t w ∈ (items v)) : w ∈ entries v t := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hs
    cases e
    exact hv
  · obtain ⟨_,_,e⟩ := List.mem_map.mp h
    cases e

theorem find_item {n : Nat} {xs : List Item} {q : Item} (len : xs.length = n)
    (h : q ∈ xs) : ∃ i : Fin n, xs[i.val]'(i.isLt.trans_eq len.symm) = q := by
  obtain ⟨j,hj,hq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j,hj.trans_eq len⟩, hq⟩

theorem indexed_row {t w} (h : w ∈ entries v t) : ∃ j, item v j = Item.row t w := by
  have ht : t ∈ tables := by cases t <;> decide
  delta item
  apply find_item (item_count v)
  rw [items]
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w,h,rfl⟩⟩

def pointFor (pr : Prior v E p) (τ : Fin (dim v p) → E) : Item → Fin (dim v p) → E
  | .row _ _ => τ | .leaf t => priorPoint v pr t

def targetFor (pr : Prior v E p) : Item → E
  | .row _ _ => 0 | .leaf t => pr.claimed t

def basisImage (pr : Prior v E p) (k : ℕ) := pr.embed (BitVec.ofNat 64 (2^k))

def target (pr : Prior v E p) (α : E) := ∑ j : Fin ((batchDegree v)+1), α^j.val * targetFor v pr (item v j)

/-- Native terminal v expression, also used with indeterminates as its coordinates. -/
def terminal {R : Type*} [CommRing R] (c : E →+* R) (pr : Prior v E p) (τ : Fin (dim v p) → E)
    (α : E) (x : Fin (dim v p) → R) (inputs : Inputs R) : R :=
  ∑ j : Fin ((batchDegree v)+1), c (α^j.val) * selector v (item v j).table (c ∘ pointFor v pr τ (item v j)) x *
    body v (c ∘ basisImage v pr) inputs (item v j)

/-- The polynomial reduced by the quartic rounds, with the physical columns fixed. -/
def row_table_poly (pr : Prior v E p) (g : Stack (2^p)) (τ : Fin (dim v p) → E) (α : E) :
    Poly v E p := terminal v C pr τ α X (committed v pr g)

theorem body_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (f : ℕ → R) (u : Inputs R) (q : Item) :
    h (body v f u q) = body v (h ∘ f) (fun t => h ∘ u t) q := by
  cases q <;> simp [body, Form.map_value, Function.comp_def]

theorem eval_row (pr : Prior v E p) (g : Stack (2^p)) (τ x : Fin (dim v p) → E) (α : E) :
    eval x (row_table_poly v pr g τ α) =
      terminal v (RingHom.id E) pr τ α x (fun t k => eval x (committed v pr g t k)) := by
  simp [row_table_poly, terminal, selector, body_map, Function.comp_def, apply_ite (eval x)]

end
end MldsaGkr.Proof.Protocol.Physical.Row
