import MldsaGkr.Proof.Protocol.KeccakLayerPrice
import MldsaGkr.Proof.Protocol.ProductPrice
import MldsaGkr.Proof.Protocol.FamilyPrice

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

private theorem work_len {k : Nat} (hk : 8 < k) : (Fits.workOps (grindingBits k)).length = 1 := by
  simp [Fits.workOps,positive_work hk]

theorem product_len (p : Nat) : (Tariff.product p).length = (productPlan p).length := by
  have cost : (Fits.workOps (grindingBits (2^p*5720))).length = 1 := work_len (by have := Nat.two_pow_pos p; lia)
  simp [Tariff.product,productPlan,reads,cost,List.length_flatMap,levelsLength,Nat.add_assoc]
  lia

theorem row_len (p : Nat) : (Tariff.row p).length = (rowOps p).length := by
  simp [Tariff.row,rowOps,Tariff.copies,Verifier.draws,work_len (show 8 < 14+p+451+5 by lia)]
  ; lia

theorem keccak_len {p : Nat} (lo : 4 ≤ p) : (Tariff.keccak p).length = (keccakOps p).length := by
  simp [Tariff.keccak,keccakOps,Tariff.copies,Verifier.draws,reads,List.length_flatten,
    work_len (show 8 < p+7 by lia),krLayerLength,Nat.add_assoc]
  lia

theorem family_len (p : Nat) (f : Verifier.Family) :
    (Tariff.family p f).length = (familyOps p f).length := by
  suffices ∀ {α} (g : Verifier.Family) (ls : List (List α)) (e : Nat),
      (Tariff.gadget p g ls e).length = (gadgetOps p g ls e).length by cases f <;> apply this
  intro α g ls e
  have big : 8 < p+10+e+log2Ceil (ls.getLast?.getD []).length := by lia
  simp only [Tariff.gadget,gadgetOps,List.length_append,List.length_singleton,
    List.length_replicate,List.length_flatMap,apply_ite List.length,fixedLength,
    Tariff.copies,Verifier.draws,reads,work_len big,List.length_nil]

theorem linear_len (p : Nat) : (Tariff.linear p).length = (linearOps p).length := by
  simp [Tariff.linear,linearOps,Tariff.copies,reads,Verifier.draws,work_len (show 8 < 20+p+684 by lia)]
  ; lia

end MldsaGkr.Proof.Protocol
