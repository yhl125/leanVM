import MldsaGkr.Security128.Splice
import MldsaGkr.Contraction.Sets.Edges

namespace MldsaGkr.Security128.Sets

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Guest.Batch
open MldsaGkr.Contraction.Sets
open OracleComp OracleSpec
open scoped ENNReal

variable {im : Image}

theorem image_log (h : CommonImage im) : Nat.log2 im.bytecode.length = 25 := by
  rw [h.size, Nat.log2_two_pow]

theorem image_pad (h : CommonImage im) :
    im.bytecode.length = 2 ^ Nat.log2 im.bytecode.length := by rw [image_log h, h.size]

theorem child_bounds {g : Program} {a : Node} (ok : NodeChecks g a) :
    a.children.length < 17 ∧ (a.children.map Child.summary).length < 17 ∧
    totalSlots a ≤ 214748364 := by
  have hc := ok.count
  have hs := ok.addresses.2
  rw [List.length_map]
  omega

theorem splice_cost (h : CommonImage im) :
    Nat.log2 im.bytecode.length ≤ 34 ∧ batchingQueryBound im.bytecode 17 = 279 ∧
    batchingQueryBound im.bytecode 17 ≤ 512 ∧
    batchingQueryBound im.bytecode 17 * 2^32 ≤ verifierPermCalls ∧
    31 + 2 * Nat.log2 im.bytecode.length = 81 ∧ 31 + 2 * Nat.log2 im.bytecode.length ≤ 99 := by
  have dim : Nat.log2 im.bytecode.length ≤ 34 := by rw [image_log h]; decide
  obtain ⟨queries,units⟩ := Security128.splice_cost dim
  have exactCost : batchingQueryBound im.bytecode 17 = 279 := by
    delta batchingQueryBound
    rw [image_log h]
    decide
  exact ⟨dim,exactCost,queries,by rw [exactCost]; decide,by rw [image_log h],units⟩

theorem splice_rpm (h : CommonImage im) {C : BatchAdversary} {X : ℕ}
    (hC : Common.QueryCostAtMost C Common.permutationCallCost X) :
    let v := batchingQueryBound im.bytecode 17
    spliceBad im.bytecode C ≤ ((X+v : ℕ) : ℝ≥0∞) * batchε 17 +
      (((X+v)*(X+v+1) : ℕ) : ℝ≥0∞) / 2^255 + rpmError (X+v*2^32) :=
  Security128.splice_rpm (image_pad h) hC

theorem splice_rom (h : CommonImage im) {C : OracleComp KeccakCalls (Unit × Proof)} {X : ℕ}
    (hC : C.IsTotalQueryBound X) :
    let v := batchingQueryBound im.bytecode 17
    Pr{let z ← LeanVM.Protocol.Rom.romExperiment C (verifierFam batchSeeds (boundedBatchingProgram 17 im.bytecode))}[
      z.1.2 = true ∧ StreamChildClaimFalse im.bytecode 17 z.1.1.2] ≤
      ((X+v : ℕ) : ℝ≥0∞) * batchε 17 + (((X+v)*(X+v+1) : ℕ) : ℝ≥0∞) / 2^255 := by
  have b := batch_rom (image_pad h) (show 17 ≤ 2^64 - 1 by decide) C X hC
  rw [failBound_batchSeeds] at b
  exact b

end MldsaGkr.Security128.Sets
