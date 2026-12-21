import MldsaGkr.Proof.Protocol.FrontLengths
import MldsaGkr.Proof.Protocol.Indexed.KeccakLayerPrice
import MldsaGkr.Proof.Protocol.Indexed.ProductPrice
import MldsaGkr.Proof.Protocol.Indexed.FamilyPrice

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Profiles (Variant layout)
open LeanVM (log2Ceil)
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

variable (v : Variant)

theorem product_len (p : Nat) : (Tariff.product v p).length = (Verifier.Sets.productPlan v p).length := by
  delta Verifier.Sets.productPlan Tariff.product Protocol.Tariff.trees
  simp only [Fits.workOps,grindingBits,ite_true,List.nil_append,
    List.length_append,reads,List.length_replicate]
  rw [Protocol.Tariff.tail_length _ _ _ (fun r x => levelsLength r (x+p) 0)]
  rfl

theorem row_len (p : Nat) : (Tariff.row v p).length = (Verifier.Sets.rowOps v p).length := by
  delta Verifier.Sets.rowOps
  simp [Tariff.row,Physical.Row.dim,Protocol.Tariff.copies,Verifier.draws,Fits.workOps,grindingBits,reads]
  lia

theorem keccak_len {p : Nat} (_lo : 4 ≤ p) : (Tariff.keccak v p).length = (Verifier.Sets.keccakOps v p).length := by
  delta Verifier.Sets.keccakOps Verifier.keccakOps
  simp [Tariff.keccak,Protocol.Tariff.copies,Verifier.draws,reads,List.length_flatten,
    Fits.workOps,grindingBits,krLayerLength,Nat.add_assoc]

theorem family_len (p : Nat) (f : Verifier.Sets.Kind) (t : Nat) :
    (Tariff.family v p f t).length = (Verifier.Sets.familyOps v p f).length := by
  suffices ∀ {α} (g : Verifier.Family) (ls : List (List α)) (e : Nat),
      (Protocol.Tariff.gadget p g ls e t).length = (gadgetOps p g ls e).length by apply this
  intro α g ls e
  simp only [Protocol.Tariff.gadget,gadgetOps,List.length_append,List.length_singleton,
    List.length_replicate,apply_ite List.length,Verifier.draws,reads,
    Fits.workOps,grindingBits,ite_true,List.nil_append]
  congr 2
  apply Protocol.Tariff.tail_length
  rintro r ⟨layer,i⟩
  dsimp only
  split
  · simp [Protocol.Tariff.copies]
  · exact fixedLength ..

theorem linear_len (p t : Nat) : (Tariff.linear p t).length = (Verifier.Sets.linearOps v p).length := by
  delta Verifier.Sets.linearOps
  simp [Tariff.linear,Protocol.Tariff.copies,reads,Verifier.draws,Fits.workOps,grindingBits]
  lia

end MldsaGkr.Proof.Protocol.Indexed
