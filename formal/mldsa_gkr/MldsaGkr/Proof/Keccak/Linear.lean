import MldsaGkr.Reduction.KeccakGkr
import MldsaGkr.Verifier.Linear
import MldsaGkr.Proof.Keccak.Table

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge MldsaGkr.Reduction.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

-- Name the two private definitions in the executable verifier so these equalities check its actual code.
local macro "programBlock" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.block))
local macro "programOutput" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.output))

local macro "unfoldLinearBlock" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.block)
  `(tactic| unfold $id:ident)
local macro "unfoldLinearOutput" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.output)
  `(tactic| unfold $id:ident)

private theorem pure_id {α} (a : α) : (pure a : Id α) = a := rfl

theorem program_block (n p i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) :
    programBlock n p i t l word lit = Native.block (· + ·) n p i t l word lit := by
  unfoldLinearBlock
  simp only [Native.block, Id.run, pure_id, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne]

theorem program_output (n p i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) :
    programOutput n p i t l word lit = Native.output (· + ·) n p i t l word lit := by
  unfoldLinearOutput
  simp only [Native.output, program_block]
  rfl

abbrev embedLane (x : UInt64) := Verifier.pinE_embed x.toBitVec

theorem embed_xor (x y : UInt64) : embedLane (x ^^^ y) = embedLane x + embedLane y := by
  change ofK (K.ofLane (x ^^^ y)) = ofK (K.ofLane x) + ofK (K.ofLane y)
  rw [← ofK_add]
  rfl

theorem embed_zero : embedLane 0 = 0 := by change ofK 0 = 0; exact ofK_zero

theorem embed_lit (c : Nat) : embedLane c.toUInt64 = eOfNat c := rfl

theorem block_embed (n p i t l : Nat) (w : Nat → Nat → UInt64) :
    Native.block (· + ·) n p i t l (fun i j => embedLane (w i j)) eOfNat =
      embedLane (Native.block (· ^^^ ·) n p i t l w Nat.toUInt64) := by
  simp only [Native.block,apply_ite embedLane, embed_xor, embed_zero, embed_lit]

theorem output_embed (n p i t l : Nat) (w : Nat → Nat → UInt64) :
    programOutput n p i t l (fun i j => embedLane (w i j)) eOfNat =
      embedLane (Native.output (· ^^^ ·) n p i t l w Nat.toUInt64) := by
  rw [program_output]
  unfold Native.output
  by_cases h : t%8 < 6
  · simp [h]
  · simp only [h, ↓reduceIte,Id.run]
    split <;> try rfl
    split <;> try rfl
    split_ifs <;> simp [pure_id,embed_xor,block_embed]

/-- The executable verifier evaluates this function separately on word taps and on public literals. -/
private theorem split_block (n p i t l : Nat) (w : Nat → Nat → E) (c : Nat → E) :
    Native.block (· + ·) n p i t l w c =
      Native.block (· + ·) n p i t l w (fun _ => 0) +
      Native.block (· + ·) n p i t l (fun _ _ => 0) c := by
  simp only [Native.block, ite_add_ite, add_zero, zero_add,ite_self]

theorem split_output (n p i t l : Nat) (w : Nat → Nat → E) (c : Nat → E) :
    programOutput n p i t l w c =
      programOutput n p i t l w (fun _ => 0) + programOutput n p i t l (fun _ _ => 0) c := by
  simp only [program_output,Native.output,Id.run,pure_id]
  split <;> simp
  split <;> try simp
  split <;> try simp
  split_ifs <;> simp [split_block n p i _ l w c,add_assoc]

open MldsaGkr (HeaderShape)
open StatementTree (Shape)
open Finset

/-- The scalar discrepancy uses the two contributions of each output lane in linearAt. -/
def laneValue (n : HeaderShape) (g : Records.Stack n.size) (inst : List E) (l : Fin 25) : E :=
  ∑ i ∈ range n.size, ∑ t ∈ range 128,
    (eqKernel inst).toArray.getD (i+n.size*t) 0 *
      (programOutput n.val n.depth i t l (fun j a => embedLane (PhysicalKeccak.readWord n g j a)) (fun _ => 0) +
       programOutput n.val n.depth i t l (fun _ _ => 0) eOfNat)

theorem laneValue_eq (n : HeaderShape) (g : Records.Stack n.size) {inst : List E} (hi : inst.length = height n)
    (l : Fin 25) : laneValue n g inst l = stepMle (height n) inst (wiredK n g · l) := by
  rw [laneValue, stepMle, stepCount, Nat.mul_comm n.size, Finset.sum_range_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro i h
  have ht' := mem_range.mp ht
  have hi' := mem_range.mp h
  have pos : 0 < n.size := by unfold HeaderShape.size Shape.size; lia
  have lt : i+n.size*t < 2^inst.length := by
    rw [hi,stepCount]
    calc
      _ < n.size*(t+1) := by rw [Nat.mul_succ]; lia
      _ ≤ _ := Nat.mul_le_mul_left _ ht'
  rw [←split_output,output_embed, nativeOutput_eq n g ⟨i,hi'⟩ t l ht' l.isLt]
  rw [Nat.add_comm (n.size*t) i]
  simp [wiredK, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi',
    Array.getD_eq_getD_getElem?, ←List.getD_eq_getElem?_getD,eqKernel_getD,lt]
  exact Or.inl rfl

end MldsaGkr.Proof.Keccak
