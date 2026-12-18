import MldsaGkr.Proof.Protocol.Meter
namespace MldsaGkr.Proof.Protocol
open LeanVM (log2Ceil)

variable {α : Type}
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

namespace Tariff
def copies (ops : List Op) (n : Nat) := List.replicate ops.length n
def nextCost (n t : Nat) := if n = 0 then t else 0

/-- The last fragment alone shares its final prover message with the next challenge. -/
def withTail (t : Nat) (f : Nat → α → List Nat) : List α → List Nat
  | [] => []
  | x :: xs => f (nextCost xs.length t) x ++ withTail t f xs

theorem tail_map {β : Type} (t : Nat) (f : Nat → β → List Nat) (g : α → β) (xs : List α) :
    withTail t f (xs.map g) = withTail t (fun r x => f r (g x)) xs := by
  induction xs <;> simp [withTail, *]

theorem tail_length (t : Nat) (f : Nat → α → List Nat) (g : α → List Op)
    (eq : ∀ r x, (f r x).length = (g x).length) (xs : List α) :
    (withTail t f xs).length = (xs.flatMap g).length := by
  induction xs with
  | nil => rfl
  | cons x _ ih => rw [withTail,List.flatMap_cons,List.length_append,List.length_append,eq,ih]

def levels (t : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, k => copies (rounds 2 k) 3 ++ [0,1+nextCost n t,0] ++ levels t n (k+1)

def trees (p t : Nat) := withTail t (fun r rho => levels r (rho+p) 0)

def product (p : Nat) := [0] ++ List.replicate 6 0 ++ trees p (14+p+456) Data.productRhos

def row (p : Nat) := List.replicate (14+p+1) 0 ++ copies (rounds 4 (14+p)) 4 ++
  copies (Data.rowTemplates.flatMap (fun t => reads (t.columns-t.views))) 0 ++ List.replicate 11 (p+7)

def linear (p t : Nat) := List.replicate (20+p+1) 0 ++ copies (rounds 2 (22+p)) 2 ++
  List.replicate 64 t

def fixedLayer (width gateBits t : Nat) := List.replicate productBits 92 ++ [0] ++
  copies (rounds 2 width) 3 ++ copies (rounds 3 gateBits) 3 ++ [2,2,2+t,0]

def atTargets (f : Family) (t : Nat) := if f = .pw then t else 0

def gadget (p : Nat) (f : Family) (layers : List (List α)) (extra t : Nat) :=
  let k := p+10+extra
  let bits := k+log2Ceil (layers.getLast?.getD []).length
  List.replicate bits 0 ++ [0] ++
    withTail (atTargets f t) (fun r (layer,i) =>
      if f != .pw && i == 3 then copies (rounds 2 10) 3 else fixedLayer (k-4) (log2Ceil layer.length) r)
      layers.zipIdx.reverse ++
    (if f = .pw then [] else List.replicate 8 t)

def family (p : Nat) (f : Family) (t : Nat) : List Nat := match f with
  | .eightButterflies => gadget p .eightButterflies Data.butterfly 3 t
  | .fourButterflies => gadget p .fourButterflies Data.butterfly 2 t
  | .oneButterfly => gadget p .oneButterfly Data.butterfly 0 t
  | .pw => gadget p .pw Data.pointwise 0 t

def keccakLayer (width : Nat) := List.replicate productBits 92 ++ [0] ++
  copies (rounds 2 width) 3 ++ copies (rounds 3 keccakLocalBits) 3 ++ [4,4,4,0]

def keccak (p : Nat) := List.replicate (p+7) 0 ++ List.replicate 25 6 ++
  List.replicate 5 0 ++ List.replicate keccakSegmentBits 0 ++ [2] ++
  (List.replicate keccakDepth (keccakLayer (p+7-4+keccakSegmentBits))).flatten ++
  [0] ++ copies (rounds 2 (p+7+qkeccakSlotBits)) 2 ++ List.replicate kBits (p+20)
end Tariff

open scoped ENNReal

theorem nextCost_le {T : ℝ≥0∞} {t} (h : T ≤ rawError t) (n) :
    nextLead n T ≤ rawError (Tariff.nextCost n t) := by
  unfold nextLead Tariff.nextCost
  split
  · exact h
  · exact zero_le

theorem addCost_le (d : Nat) {T : ℝ≥0∞} {t} (h : T ≤ rawError t) :
    rawError d + T ≤ rawError (d+t) := by
  rw [←raw_add]
  exact add_le_add le_rfl h

end MldsaGkr.Proof.Protocol
