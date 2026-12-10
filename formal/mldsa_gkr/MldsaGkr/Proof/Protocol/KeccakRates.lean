import MldsaGkr.Proof.Protocol.Meter
import MldsaGkr.Proof.Protocol.PriceTactics
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 16000

theorem errRaw (k : Nat) : errE k = rawError k := by simp [errE,rawError,div_eq_mul_inv]

theorem doomReadsRate {β : Type} {C : List Ev → Set β} {T ε k} (hs : Stable C) (A hT n)
    (le : T≤rawError k) : Meter.Rate (doomReadN (εmax:=ε) (T:=T) hs A hT n) k := by
  induction n with
  | zero =>
    rw [doomReadN]
    apply Meter.noTail (Meter.read _ le)
    exact fun _ => .ret _
  | succ n ih =>
    rw [doomReadN]
    apply Meter.uniform
    · meter_peel
      exact Meter.read _ zero_le
    · intro _ _ _
      exact Meter.noTail ih fun _ => .ret _

theorem krReadsRate {β : Type} {C : List Ev → Set β} {T ε k} (hs : Stable C) (A hT n)
    (le : T≤rawError k) : Meter.Rate (KeccakGkr.readNSpec (εmax:=ε) (T:=T) hs A hT n) k := by
  cases n with
  | zero => exact Meter.noMoves (.ret _)
  | succ n => rw [KeccakGkr.readNSpec]; meter_peel; exact doomReadsRate _ _ _ _ le

theorem krMessageRate {β : Type} {C : List Ev → Set β} {T ε k} (hs : Stable C)
    (A hT count hc claim mode) (width : count=3 ∨ count=4) (le : T≤rawError k) :
    Meter.Rate (KeccakGkr.roundSpec (εmax:=ε) (T:=T) hs A hT count hc claim mode) k := by
  have z : grindingBits (count-1)=0 := by rcases width with rfl|rfl <;> decide
  have zz : grindingBits (count-1+1)=0 := by rcases width with rfl|rfl <;> decide
  cases mode with
  | none =>
    rw [KeccakGkr.roundSpec]
    apply Meter.uniform (Meter.read _ (by simpa only [z,ite_true] using le))
    intro _ _ _
    apply Meter.uniform (krReadsRate _ _ _ _ (by simpa only [z,ite_true] using le))
    intro _ _ _
    apply Meter.noMoves
    rw [z]
    exact .ret _
  | some r =>
    rw [KeccakGkr.roundSpec]
    apply Meter.congr
    apply Meter.uniform (doomReadsRate _ _ _ _ (by simpa only [zz,ite_true] using le))
    intro _ _ _
    apply Meter.noMoves
    rw [zz]
    exact .ret _

theorem krPlainRate {β : Type} [Finite β] {C : List Ev → Set β} {ε T d N count k} {L₀ : Nat}
    (hs : Stable C) (hc R) {F : β → List E → E} (hF : PlainFamily F d N) (hw hd hT he n acc v len)
    (width : count=3 ∨ count=4) (le : (L₀:ℝ≥0∞)*errE d+T ≤ rawError k) :
    Meter.Rate (sumcheckSpec (εmax:=ε) (T:=T) (count:=count) (L₀:=L₀) hs hc R hF hw hd hT he n acc v len) k := by
  induction n generalizing acc v with
  | zero => exact Meter.noMoves (.ret _)
  | succ n ih =>
    rw [sumcheckSpec]
    apply Meter.uniform
    · meter_peel
      apply krMessageRate _ _ _ _ _ _ _ width le
    · intro msg _ _
      split
      · apply Meter.uniform (Meter.noMoves noMoves_sampleE)
        intro x _ _
        exact Meter.noTail (ih _ _ _) fun _ => .ret _
      · meter_peel
        exact Meter.dead

theorem krPackRate {β : Type} [Finite β] {C : List Ev → Set β} {ε T d k} {L₀ : Nat}
    (hs : Stable C) (hc R) {F : β → List E → E} {r : List E} (hF : EqFamily F r d)
    (hd hT he rs acc v len) (le : (L₀:ℝ≥0∞)*errE (d+1)+T ≤ rawError k) :
    Meter.Rate (packSpec (εmax:=ε) (T:=T) (L₀:=L₀) hs hc R hF hd hT he rs acc v len) k := by
  induction rs generalizing acc v with
  | nil => exact Meter.noMoves (.ret _)
  | cons rk rs ih =>
    rw [packSpec]
    apply Meter.uniform
    · meter_peel
      apply krMessageRate _ _ _ _ _ _ _ (Or.inl rfl) le
    · intro msg _ _
      split
      · apply Meter.uniform (Meter.noMoves noMoves_sampleE)
        intro x _ _
        apply Meter.noTail
        · meter_peel
          exact ih _ _ _
        · exact fun _ => .ret _
      · meter_peel
        exact Meter.dead

end
end MldsaGkr.Proof.Protocol

