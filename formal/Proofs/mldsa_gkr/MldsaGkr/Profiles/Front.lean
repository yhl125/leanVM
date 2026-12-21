import MldsaGkr.Profiles.Schedule
import MldsaGkr.Security128.Front

namespace MldsaGkr.Profiles
open Security128 (Group single triple)
open LeanVM (log2Ceil)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def linearMix (a : Layout) (p : Nat) := p + a.drawDim + a.linearItems - 1
def rowMix (a : Layout) (p : Nat) := p + a.rowLog + a.equations + a.productLogs.length - 1

def familyGroups (a : Layout) (p i : Nat) (key : String) : List Group :=
  let k := p + a.familyLogs.getD i 0
  let pw := i == 3
  let widths := if pw then a.pointwise else a.butterfly
  single (key ++ "_start") (k + log2Ceil (widths.getLast?.getD 0)) ::
    widths.zipIdx.flatMap fun (width,j) =>
      if !pw && j == 3 then [single (key ++ "_selector") 3 10]
      else [single (key ++ "_rmfe") 92, single (key ++ "_pack") 3 (k-4),
        single (key ++ "_position") 3 (log2Ceil width),
        ⟨[(key ++ "_beta",2)] ++ (if pw && j == 0 then [("linear_mix",linearMix a p)] else []),1⟩]

def groups (x : Variant) (p : Nat) : List Group :=
  let a := layout x
  let ds := a.productLogs.map (p + ·)
  let k := p + a.keccakLog
  [single "product_beta" (a.degree * 2^p),
   single "product_normalized" 3 ((ds.map pairs).sum),
   single "product_y" 1 (ds.sum - 1),
   ⟨[("product_y",1),("row_mix",rowMix a p)],1⟩,
   single "row_round" 4 (p+a.rowLog), single "keccak_instance" k,
   single "keccak_lanes_segment" 6, single "keccak_rmfe" 92 12,
   single "keccak_pack_segment" 3 (12*(k-3)), single "keccak_position" 3 132,
   single "keccak_beta_gamma" 4 12, single "keccak_step" 2 k,
   single "keccak_slot" 2 6, single "linear_round" 2 (p+a.base+6)] ++
    ["butterfly8","butterfly4","butterfly1","pointwise"].zipIdx.flatMap
      fun (key,i) => familyGroups a p i key

def front (x : Variant) (p : Nat) : List Price :=
  (row x p).ordered.map fun (d,m) => ⟨d,grindingBits d,m⟩

def usesOf (gs : List Group) := gs.flatMap fun g =>
  g.parts.map fun (key,d) => (key,d,g.repetitions)

def fits (gs : List Group) (bits limit : Nat) (key : String) : Bool :=
  let xs := (usesOf gs).filter (·.1 == key)
  !xs.isEmpty && xs.all (fun x => decide (x.2.1 * 2^bits ≤ 2^192)) &&
    decide ((xs.map (·.2.2)).sum ≤ limit)

def frontOKFor (gs : List Group) (ps : List Price) (table : List (String × Nat × Nat)) :=
  (gs.map Group.row == ps.map triple) &&
    (usesOf gs).all (fun x => table.any (·.1 == x.1)) &&
    table.all fun b => fits gs b.2.1 b.2.2 b.1

theorem front_44 (p b m : Nat) (key : String) :
    Security128.uses p = usesOf (Security128.groups p) ∧
    Security128.fitsBudget p b m key = fits (Security128.groups p) b m key ∧
    Security128.frontOK p =
      frontOKFor (Security128.groups p) (frontPrices p) Security128.frontBudget := ⟨rfl,rfl,rfl⟩

/-- One numerator for the key, and the sum over all its appearances. -/
def summary (gs : List Group) (key : String) :=
  let xs := (usesOf gs).filter (·.1 == key)
  let d := (xs.head?.map (·.2.1)).getD 0
  (d, (xs.map (·.2.2)).sum)

def uniform (gs : List Group) (key : String) :=
  ((usesOf gs).filter (·.1 == key)).all (fun t => t.2.1 == (summary gs key).1)

def named (x : Variant) (p : Nat) :=
  (data x).budget.map fun t => summary (groups x p) t.1

def joined (gs : List Group) :=
  (gs.filter fun g => g.parts.length > 1).map fun g => g.row.1

abbrev FrontFacts (x : Variant) (p : Nat) : Prop :=
  let gs := groups x p
  let table := (data x).budget
  frontOKFor gs (front x p) table = true ∧
  table.all (fun b => uniform gs b.1) = true ∧ named x p = (row x p).uses ∧
  joined gs = (row x p).joined ∧ joined gs = [1+rowMix (layout x) p,2+linearMix (layout x) p] ∧
  (gs.map Group.repetitions).sum = (row x p).count ∧
  gs.all (fun g => decide (0 < g.repetitions)) = true

theorem front_checked (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) : FrontFacts x p := by
  have all : (List.range' 4 20).all (fun i => decide (FrontFacts x i)) = true := by
    cases x <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p (in_range lo hi))

theorem front128 (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) :
    (groups x p).map Group.row = (front x p).map triple ∧
    (∀ t ∈ usesOf (groups x p), (data x).budget.any (·.1 == t.1) = true) ∧
    ∀ b ∈ (data x).budget, fits (groups x p) b.2.1 b.2.2 b.1 = true := by
  have h := (front_checked x lo hi).1
  simp only [frontOKFor, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem front_use (x : Variant) {p b m : Nat} {key : String} (lo : 4 ≤ p) (hi : p ≤ 23)
    (h : (key,b,m) ∈ (data x).budget) :
    let xs := (usesOf (groups x p)).filter (·.1 == key)
    xs ≠ [] ∧ (∀ t ∈ xs, t.2.1 * 2^b ≤ 2^192) ∧ (xs.map (·.2.2)).sum ≤ m := by
  have ok := (front128 x lo hi).2.2 _ h
  simp only [fits, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at ok
  exact ⟨fun he => by have := ok.1.1; rw [he] at this; contradiction, ok.1.2, ok.2⟩

/-- Depth 23 attains all repetition ceilings and needs each stated exponent. -/
theorem allocation (x : Variant) :
    let table := (data x).budget
    table.length = 38 ∧ (table.map Prod.fst).Nodup ∧
    table.map Prod.snd = (named x 23).map (fun t => (192-log2Ceil t.1,t.2)) ∧
    (table.map (fun t => t.2.2 * 2^(192-t.2.1))).sum = (data x).units := by
  cases x <;> decide +kernel

end MldsaGkr.Profiles
