import MldsaGkr.Proof.Protocol.KeccakLayerPrice
import MldsaGkr.Proof.Protocol.ProductPrice
import MldsaGkr.Proof.Protocol.FamilyPrice

namespace MldsaGkr.Proof.Protocol
open LeanVM (log2Ceil)
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

theorem product_len (p : Nat) : (Tariff.product p).length = (productPlan p).length := by
  simp only [Tariff.product,productPlan,Tariff.trees,Fits.workOps,grindingBits,ite_true,List.nil_append,
    List.length_append,reads,List.length_replicate]
  rw [Tariff.tail_length _ _ _ (fun r x => levelsLength r (x+p) 0)]
  rfl

theorem row_len (p : Nat) : (Tariff.row p).length = (rowOps p).length := by
  simp [Tariff.row,rowOps,Tariff.copies,Verifier.draws,Fits.workOps,grindingBits,reads]
  lia

theorem keccak_len {p : Nat} (_lo : 4 ≤ p) : (Tariff.keccak p).length = (keccakOps p).length := by
  simp [Tariff.keccak,keccakOps,Tariff.copies,Verifier.draws,reads,List.length_flatten,
    Fits.workOps,grindingBits,krLayerLength,Nat.add_assoc]

theorem family_len (p : Nat) (f : Verifier.Family) (t : Nat) :
    (Tariff.family p f t).length = (familyOps p f).length := by
  suffices ∀ {α} (g : Verifier.Family) (ls : List (List α)) (e : Nat),
      (Tariff.gadget p g ls e t).length = (gadgetOps p g ls e).length by cases f <;> apply this
  intro α g ls e
  simp only [Tariff.gadget,gadgetOps,List.length_append,List.length_singleton,
    List.length_replicate,apply_ite List.length,Verifier.draws,reads,
    Fits.workOps,grindingBits,ite_true,List.nil_append]
  congr 2
  apply Tariff.tail_length
  rintro r ⟨layer,i⟩
  dsimp only
  split
  · simp [Tariff.copies]
  · exact fixedLength ..

theorem linear_len (p t : Nat) : (Tariff.linear p t).length = (linearOps p).length := by
  simp [Tariff.linear,linearOps,Tariff.copies,reads,Verifier.draws,Fits.workOps,grindingBits]
  lia

end MldsaGkr.Proof.Protocol
