import InnerProver.Values.All
import LeanVM.KernelRfl
import MldsaGkr.Reduction.RowConstraints.Templates

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows
open Reduction.RowConstraints (Wire)

def aux {B : Type} [AndOp B] : Circuit B → List B
  | .ret _ => []
  | .gate a b k => (a &&& b) :: aux (k (a &&& b))

def build {B : Type} [AndOp B] (c : Circuit B) := (aux c,c.eval.1)

private def laneWord (c u : Nat → UInt64) : Wire → UInt64
  | .zero => 0 | .col i => c i | .pub i => u i
  | .xor a b => laneWord c u a ^^^ laneWord c u b
  | .prod a b => laneWord c u a &&& laneWord c u b
  | .flip a => ~~~(laneWord c u a)

def lsb (j : Nat) (x : UInt64) := x.toNat.testBit j

private theorem lsb_word (c u : Nat → UInt64) (j : Nat) (hj : j < 64) (w : Wire) :
    lsb j (laneWord c u w) = w.bit (lsb j ∘ c) (lsb j ∘ u) := by
  induction w with
  | col | pub => rfl
  | zero => simp [lsb,laneWord,Wire.bit]
  | xor a b ia ib =>
    simp only [laneWord,Wire.bit,← ia,← ib,lsb,UInt64.toNat_xor,Nat.testBit_xor]
  | prod a b ia ib =>
    simp only [laneWord,Wire.bit,← ia,← ib,lsb,UInt64.toNat_and,Nat.testBit_and]
  | flip a ia =>
    simp only [laneWord,Wire.bit,← ia,lsb]
    change (~~~(laneWord c u a).toBitVec).getLsbD j = _
    rw [BitVec.getLsbD_not,decide_eq_true hj,Bool.true_and]
    rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

-- RowConstraints.entries_bit specializes inspected residuals. We also need honest ANDs.
private theorem bool_spec (t : Table) (c u : Nat → Bool) :
    build (template t c u) =
      Prod.map (List.map (Wire.bit c u)) (List.map (Wire.bit c u))
        (build (template t Wire.col Wire.pub)) := by
  cases t <;> kernel_rfl

private theorem word_spec (t : Table) (c u : Nat → UInt64) :
    build (template t c u) =
      Prod.map (List.map (laneWord c u)) (List.map (laneWord c u))
        (build (template t Wire.col Wire.pub)) := by
  cases t <;> kernel_rfl

theorem gate_count (t : Table) (c u : Nat → UInt64) :
    (aux (template t c u)).length = t.gates := by
  change (build _).1.length = _
  rw [word_spec]
  simp only [Prod.map_fst,List.length_map]
  cases t <;> decide +kernel

theorem transfer (t : Table) (c u : Nat → UInt64) (j : Nat) (hj : j < 64) :
    (aux (template t c u)).map (lsb j) = aux (template t (lsb j ∘ c) (lsb j ∘ u)) ∧
    (template t c u).eval.1.map (lsb j) = (template t (lsb j ∘ c) (lsb j ∘ u)).eval.1 := by
  suffices Prod.map (List.map (lsb j)) (List.map (lsb j)) (build (template t c u)) =
      build (template t (lsb j ∘ c) (lsb j ∘ u)) from
    ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩
  rw [word_spec,bool_spec]
  have eq : lsb j ∘ laneWord c u = Wire.bit (lsb j ∘ c) (lsb j ∘ u) := funext (lsb_word c u j hj)
  simp [Prod.map,List.map_map,eq]

end MldsaGkr.Prover.Pack
