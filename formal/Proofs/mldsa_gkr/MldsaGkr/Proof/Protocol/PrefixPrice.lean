import MldsaGkr.Proof.Protocol.ProductPrice
import MldsaGkr.Proof.Protocol.RingPrice
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 450000

theorem Meter.commit {pr : List Ev → Prop} {post : Unit → List Ev → Prop} {ht w r h T ε hT n}
    (le : T ≤ rawError n) : Meter.Rate (Spec.commitP (Pre:=pr) (Post:=post) (εmax:=ε) (T:=T) ht w r h hT) n := by
  exact ⟨(Opening.Priced.commit (h:=h) (hT:=hT) (i:=0) (cap:=fun _ _ => rawError n) le).bound⟩

theorem oodProductBill {U} (n : Verifier.Subject) (hp d) {entry} (O : OodStep U n d entry) {fee} (rate : Meter.Rate O fee) :
    Meter.Bill (oodProductWith n hp d O) (Tariff.copies (oodOps n.depth) fee ++ Tariff.product n.depth) := by
  unfold oodProductWith
  apply Meter.prefixRate (oodFit _)
  · exact rate
  · intro o _
    apply Meter.noTail
    · meter_peel
      apply Meter.casesPre
      intro H
      apply Meter.anchored
      meter_peel
      unfold productFromSep
      meter_peel
      apply productBill
    · exact fun _ => .ret _

end
end MldsaGkr.Proof.Protocol
