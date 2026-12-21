import MldsaGkr.Profiles.Commitments
import MldsaGkr.Profiles.Front
import MldsaGkr.Soundness.CensusTotal

namespace MldsaGkr.Profiles
open MldsaGkr.Verifier
open LeanVM (log2Ceil)

set_option genSizeOf false
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

/-- Consecutive scalar reads followed by a single group of adjacent draws.
Identical rounds can be repeated without storing the expanded operation list. -/
structure Exchange where
  inputs : Nat
  draws : Nat
  fee : Nat
  times : Nat

def Exchange.ops (e : Exchange) : List Op :=
  (List.replicate e.times (reads e.inputs ++ Verifier.draws e.draws)).flatten

def Exchange.fees (e : Exchange) :=
  (List.replicate e.times (List.replicate e.inputs e.fee ++ List.replicate e.draws 0)).flatten

def Exchange.pair (e : Exchange) := (e.fee, e.times)

def product (a : Layout) (p : Nat) : List Exchange :=
  ⟨1,1,a.degree * 2^p,1⟩ :: a.productLogs.zipIdx.flatMap fun (rho,i) =>
    let k := rho+p
    (List.range k).flatMap fun j =>
      let first := i == 0 && j == 0
      let last := i+1 == a.productLogs.length && j+1 == k
      [⟨2,1,3,j⟩, ⟨if first then 8 else 2, if last then p+a.rowLog+2 else 1,
        if last then 1+rowMix a p else 1,1⟩]

def keccak (a : Layout) (p : Nat) : List Exchange :=
  let k := p + a.keccakLog
  [⟨a.openings,k,k,1⟩, ⟨25,6,6,1⟩] ++
    (List.range 12).flatMap (fun i =>
      [⟨if i == 0 then 48 else 47,1,92,1⟩, ⟨2,1,3,k-3⟩, ⟨3,1,3,11⟩,
       ⟨3,if i == 11 then 2 else 1,4,1⟩]) ++ [⟨2,1,2,k+6⟩]

def gadget (a : Layout) (p i : Nat) : List Exchange :=
  let k := p + a.familyLogs.getD i 0
  let pw := i == 3
  let widths := if pw then a.pointwise else a.butterfly
  let bits := k + log2Ceil (widths.getLast?.getD 0)
  ⟨if i == 0 then 64 else 8,bits,bits,1⟩ :: widths.zipIdx.reverse.flatMap fun (width,j) =>
    let last := pw && j == 0
    if !pw && j == 3 then [⟨2,1,3,10⟩] else
    [⟨if j+1 == widths.length then 48 else 47,1,92,1⟩, ⟨2,1,3,k-4⟩,
     ⟨3,1,3,log2Ceil width⟩,
     ⟨3,if last then p+a.drawDim+2 else 1,if last then 2+linearMix a p else 2,1⟩]

/-- Transcript order reverses the gadget layers and interleaves product rounds. -/
def exchanges (x : Variant) (p : Nat) : List Exchange :=
  let a := layout x
  product a p ++ [⟨4,1,4,p+a.rowLog⟩] ++ keccak a p ++
    (List.range 4).flatMap (gadget a p) ++ [⟨2,1,2,17+p+6⟩]

def headOps (p : Nat) := reads 4 ++ [.commit (p+12) 64] ++ draws (17+p)
def prefixOpsFor (x : Variant) (p : Nat) :=
  headOps p ++ (exchanges x p).flatMap Exchange.ops ++ (reads 64 ++ draws 32)

/-- Group repeated zero-work prices by numerator, independent of traversal order. -/
def insertCount (d m : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(d,m)]
  | (e,n)::tail =>
    if d = e then (e,n+m)::tail
    else if d < e then (d,m)::(e,n)::tail else (e,n)::insertCount d m tail

def tally (xs : List (Nat × Nat)) :=
  xs.foldr (fun t ys => insertCount t.1 t.2 ys) []

def total (w : Census.Weight) (xs : List (Nat × Nat)) :=
  (xs.map fun t => t.2 * w 0 t.1).sum

theorem insert_total (w : Census.Weight) (d m : Nat) (xs : List (Nat × Nat)) :
    total w (insertCount d m xs) = m * w 0 d + total w xs := by
  induction xs with
  | nil => simp [insertCount,total]
  | cons x xs ih =>
    obtain ⟨e,n⟩ := x
    rw [insertCount]
    unfold total at ih ⊢
    split_ifs <;> simp only [List.map_cons,List.sum_cons, *, Nat.add_mul] <;> omega

theorem tally_total (w : Census.Weight) (xs : List (Nat × Nat)) :
    total w (tally xs) = total w xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change total w (insertCount t.1 t.2 (tally xs)) = _
    rw [insert_total, ih]
    rfl

abbrev ExchangeFacts (x : Variant) (p : Nat) : Prop :=
  let es := exchanges x p
  es.all (fun e => decide (0 < e.inputs ∧ 0 < e.draws)) = true ∧
  tally (es.map Exchange.pair) = tally (row x p).ordered

theorem exchange_facts (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) : ExchangeFacts x p := by
  have all : (List.range' 4 20).all (fun i => decide (ExchangeFacts x i)) = true := by
    cases x <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p (in_range lo hi))

theorem exchange_total (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) (w : Census.Weight) :
    total w ((exchanges x p).map Exchange.pair) = Census.classWeight w (front x p) := by
  rw [←tally_total, (exchange_facts x lo hi).2, tally_total]
  simp [total, Census.classWeight, front, grindingBits, Function.comp_def]

end MldsaGkr.Profiles
