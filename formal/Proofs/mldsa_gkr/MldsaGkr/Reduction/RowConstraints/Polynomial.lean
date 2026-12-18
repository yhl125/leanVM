import MldsaGkr.Reduction.RowConstraints.Geometry
import MldsaGkr.Reduction.RowConstraints.Templates

namespace MldsaGkr.Reduction.RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.Records MldsaGkr.Rows
open MldsaGkr.Reduction.TerminalDraw (Bits)
open MldsaGkr.Reduction.Sumcheck MldsaGkr.Reduction.FixedProjection
open Finset MvPolynomial
noncomputable section
open scoped Classical
set_option maxRecDepth 65536

/-- The last two public columns passed to leaf() are the mask and tuple tag.
The latter is combined with the affine position word and the prior β. -/
def mask (t : Table) (u : ℕ) : Bool := match t with
  | .xa => u % 512 < 336 | .sc => u < 264 | .hd => u < 80 | .sj => u < 39
  | .rd | .ah => true | _ => false

def tagWord (t : Table) (u : ℕ) : ℕ := match t with
  | .xa => 2^36 + (u/512)*2^32
  | .sc => 2*2^36
  | .hd => 3*2^36
  | .ah => 2^36 + (u/256)*2^32 + (u%256)*2^23
  | .sj => 2*2^36 + u*2^23
  | .rd => 3*2^36 + (u/256)*2^23 + u%256
  | _ => 0

def portAt (t : Table) (name : String) (i : ℕ) := (port name (ports t)).getD i Wire.zero

def gate (t : Table) := match t with
  | .xa => portAt t "em" 0 | .sc => portAt t "eff" 0 | .hd => portAt t "active" 0
  | .rd => portAt t "h" 0 | _ => Wire.flip .zero

def wordParts (t : Table) (name : String) (width start : ℕ) :=
  (List.range width).map fun i => (start+i, portAt t name i)

def privateParts (t : Table) := match t with
  | .xa => wordParts t "v" 23 0 ++ wordParts t "ord" 8 23
  | .sc => wordParts t "y" 8 0 ++ wordParts t "n" 6 23
  | .hd => wordParts t "y" 8 0 ++ wordParts t "poly" 2 23
  | .ah => wordParts t "v" 23 0 | .sj => wordParts t "J" 8 0 | _ => []

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem port_bounds (t : Table) :
    (gate t).form.bound ≤ 1 ∧ ∀ k ∈ privateParts t, k.2.form.bound ≤ 1 := by
  have cert : decide ((gate t).form.bound ≤ 1) &&
      (privateParts t).all (fun k => decide (k.2.form.bound ≤ 1)) = true := by
    cases t <;> decide +kernel
  simpa using cert

inductive Tap | wire (i : ℕ ⊕ ℕ) | mask | tag
set_option maxHeartbeats 4000000 in
theorem leaf_inputs_in_range (t : Table) :
    (gate t).inRange t && (privateParts t).all (fun q => q.2.inRange t) = true := by
  cases t <;> decide +kernel

abbrev Inputs (R : Type*) := Table → Tap → R

/-- β, the six PRODUCT leaf claims, and the native embedding of a 64-bit K word.
The prior leaf point has only the row coordinates of its own table. -/
structure Prior (E : Type*) (p : ℕ) where
  embed : BitVec 64 → E
  beta : E
  leafRow : (t : Table) → Fin (rho t) → E
  leafPos : Table → Fin p → E
  claimed : Table → E

def priorPoint {E p} [Zero E] (pr : Prior E p) (t : Table) (i : Fin (dim p)) : E :=
  if h : i.val < rho t then pr.leafRow t ⟨_,h⟩ else
  if h : 14 ≤ i.val then pr.leafPos t ⟨i.val-14, by have := i.isLt; unfold dim at *; lia⟩ else 0

variable {E : Type*} [Field E] {p : ℕ}

def bitInput (g : Stack (2^p)) (b : Bits (dim p)) (t : Table) : ℕ ⊕ ℕ → Bool :=
  Sum.elim (fun k => if k < t.primary + t.gates then column g (posIndex b) t (localRow t b) k else false)
    (publicBit t (localRow t b))

def publicAt (pr : Prior E p) (b : Bits (dim p)) (t : Table) : Tap → E
  | .wire (.inr k) => bitE (publicBit t (localRow t b) k)
  | .mask => bitE (mask t (localRow t b))
  | .tag => pr.beta + pr.embed (BitVec.ofNat 64 (tagWord t (localRow t b))) +
      ∑ j : Fin p, (if b (j.natAdd 14) then pr.embed (BitVec.ofNat 64 (2^(40+j.val))) else 0)
  | .wire (.inl _) => 0

def committed (pr : Prior E p) (g : Stack (2^p)) : Inputs (Poly E p) := fun t tap =>
  interpolate id fun b => match tap with
    | .wire (.inl k) => bitE (bitInput g b t (.inl k))
    | k => publicAt pr b t k

inductive Item
  | row (t : Table) (w : Wire)
  | leaf (t : Table)

def items := tables.flatMap (fun t => (entries t).map (Item.row t)) ++ sources.map Item.leaf

theorem item_count : items.length = 457 := by
  rw [items, List.length_append, List.length_flatMap, List.length_map]
  change (tables.map (fun t => ((entries t).map (Item.row t)).length)).sum + sources.length = _
  simp only [List.length_map, census]
  decide

def batchDegree := termCount - 1

theorem batch_degree_value : batchDegree = 456 := by
  unfold batchDegree termCount rowCount
  rw [census]
  rfl

def item (j : Fin (batchDegree+1)) := items[j.val]'(by simpa only [item_count, batch_degree_value] using j.isLt)

theorem row_entry {t w} (h : Item.row t w ∈ items) : w ∈ entries t := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hs
    cases e
    exact hv
  · obtain ⟨_,_,e⟩ := List.mem_map.mp h
    cases e

theorem indexed_row {t w} (h : w ∈ entries t) : ∃ j, item j = Item.row t w := by
  have ht : t ∈ tables := by cases t <;> decide
  have hm : Item.row t w ∈ items :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨w,h,rfl⟩⟩)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  exact ⟨⟨j.val, by simpa only [item_count, batch_degree_value] using j.isLt⟩, hj⟩

def Item.table : Item → Table | .row t _ | .leaf t => t

def body {R : Type*} [CommRing R] (basis : ℕ → R) (inputs : Inputs R) : Item → R
  | .row t w => w.form.value (fun i => inputs t (.wire i))
  | .leaf t =>
    let privateWord := ∑ i : Fin (privateParts t).length,
      let q := (privateParts t)[i]
      basis q.1 * q.2.form.value (fun k => inputs t (.wire k))
    1 + inputs t .mask * (gate t).form.value (fun i => inputs t (.wire i)) * (1 + inputs t .tag + privateWord)

def pointFor (pr : Prior E p) (τ : Fin (dim p) → E) : Item → Fin (dim p) → E
  | .row _ _ => τ | .leaf t => priorPoint pr t

def targetFor (pr : Prior E p) : Item → E
  | .row _ _ => 0 | .leaf t => pr.claimed t

def basisImage (pr : Prior E p) (k : ℕ) := pr.embed (BitVec.ofNat 64 (2^k))

def target (pr : Prior E p) (α : E) := ∑ j : Fin (batchDegree+1), α^j.val * targetFor pr (item j)

/-- Native terminal expression, also used with indeterminates as its coordinates. -/
def terminal {R : Type*} [CommRing R] (c : E →+* R) (pr : Prior E p) (τ : Fin (dim p) → E)
    (α : E) (x : Fin (dim p) → R) (inputs : Inputs R) : R :=
  ∑ j : Fin (batchDegree+1), c (α^j.val) * selector (item j).table (c ∘ pointFor pr τ (item j)) x *
    body (c ∘ basisImage pr) inputs (item j)

/-- The polynomial reduced by the quartic rounds, with the physical columns fixed. -/
def row_table_poly (pr : Prior E p) (g : Stack (2^p)) (τ : Fin (dim p) → E) (α : E) :
    Poly E p := terminal C pr τ α X (committed pr g)

theorem Form.map_value {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (f : ℕ ⊕ ℕ → R) (w : Form) : h (w.value f) = w.value (h ∘ f) := by
  induction w with
  | affine b s => cases b <;> simp [Form.value]
  | plus _ _ a b | times _ _ a b => simp [Form.value, a, b]

theorem body_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (f : ℕ → R) (u : Inputs R) (q : Item) :
    h (body f u q) = body (h ∘ f) (fun t => h ∘ u t) q := by
  cases q <;> simp [body, Form.map_value, Function.comp_def]

theorem eval_row (pr : Prior E p) (g : Stack (2^p)) (τ x : Fin (dim p) → E) (α : E) :
    eval x (row_table_poly pr g τ α) =
      terminal (RingHom.id E) pr τ α x (fun t k => eval x (committed pr g t k)) := by
  simp [row_table_poly, terminal, selector, body_map, Function.comp_def, apply_ite (eval x)]

end
end MldsaGkr.Reduction.RowConstraints
