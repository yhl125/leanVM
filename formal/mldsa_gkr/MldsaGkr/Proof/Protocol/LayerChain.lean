import MldsaGkr.Proof.Protocol.FixedLayer

namespace MldsaGkr.Proof.Protocol

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
noncomputable section

abbrev GateTaps := List Nat × List Nat × List Nat
abbrev LayerOp := Nat × Option (List GateTaps)

/-- Reverse layer order as consumed by gadgetWith. A selection edge reads its public masks. -/
def layerCode {inputs : Nat} : {n : Nat} → Circuit inputs n → List LayerOp
  | _, .input => []
  | _, @Circuit.fixed _ prev _ prior L => (prev,some ((List.ofFn L).map wireGate)) :: layerCode prior
  | _, .select prior => (227,none) :: layerCode prior

def layerStep (p : Nat) (c : GadgetClaim) : LayerOp → VerifierProgram GadgetClaim
  | (width, some gates) => fixedLayer width gates c
  | (width, none) => selectionLayer p width c

theorem layerLog (n : Nat) : log2Ceil n = Nat.clog 2 n := by
  rcases n with _|n
  · decide
  rcases n with _|k
  · decide
  change (if k+1 = 0 then 0 else (k+1).log2+1) = _
  rw [ite_eq_right (by lia)]
  apply Nat.le_antisymm
  · apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    have h := (Nat.le_log2 (by lia : k+1 ≠ 0)).mp (le_refl (k+1).log2)
    lia
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have h := (Nat.log2_lt (by lia : k+1 ≠ 0)).mp (Nat.lt_succ_self (k+1).log2)
    lia

private def fromWire {k n} {F : GadgetClaim → VerifierProgram α} {post : α → List Ev → Prop}
    {pre : Claim E k n → Prop} (S : ∀ c, Spec (F (wireClaim c)) (fun _ => pre c) post εmsg 0 0)
    (out : GadgetClaim) : Spec (F out) (fun _ => ∃ c, out = wireClaim c ∧ pre c) post εmsg 0 0 :=
  Spec.exPre (Pre := fun c _ => out = wireClaim c ∧ pre c) fun c => by
    by_cases eq : out = wireClaim c
    · subst out
      exact (S c).mono (fun _ h => h.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h => eq h.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

def layerChainSpec {p h t inputs n} (hi : p-4 = h) (C : Circuit inputs n)
    (B : Predecessor (High h t) inputs) (c : Claim E (High h t) n) (carry : Prop) :
    Spec ((layerCode C).foldlM (layerStep p) (wireClaim c))
      (fun _ => carry ∨ c.value ≠ c.trueValue (C.eval B))
      (fun out _ => ∃ next : Claim E (High h t) inputs, out = wireClaim next ∧
        (carry ∨ next.value ≠ next.trueValue B)) εmsg 0 0 := by
  induction C with
  | input =>
    apply (Spec.ret (wireClaim c)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    exact fun _ hw => ⟨c,rfl,hw⟩
  | fixed prior L ih =>
    rw [layerCode,List.foldlM_cons]
    apply ((fixedLayerSpec L (prior.eval B) c carry (layerLog _)).mono
      (fun _ hw => hw.imp_right (fun ne eq => ne (eq.trans (scalar_output ..).symm)))
      (fun _ _ hx => hx) le_rfl le_rfl le_rfl).bind'
    intro out
    exact fromWire (F := fun v => (layerCode prior).foldlM (layerStep p) v) ih out
  | select prior ih =>
    rw [layerCode,List.foldlM_cons]
    let pt := segments (h := h) (t := t) c.point
    have e : c.point = flatPoint pt := (constraintRows_segments c.point).symm
    cases c with
    | mk val point μ a =>
      dsimp only at e
      generalize hpt : pt = z at e
      subst point
      apply (selectionLayerSpec hi (prior.eval B) a μ z val carry).bind'
      intro out
      apply (fromWire (F := fun v => (layerCode prior).foldlM (layerStep p) v) ih out).mono
        _ (fun _ _ hx => hx) le_rfl le_rfl le_rfl
      rintro _ ⟨u,y,he,hw⟩
      let next : Claim E (High h t) 227 := ⟨y,flatPoint {z with slot := u},μ,SelectionHandoff.publicWeights a u⟩
      exact ⟨next,he,hw⟩

end
end MldsaGkr.Proof.Protocol
