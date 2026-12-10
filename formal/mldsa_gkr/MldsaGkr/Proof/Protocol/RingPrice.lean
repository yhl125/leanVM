import MldsaGkr.Proof.Protocol.Tariff
import MldsaGkr.Proof.Protocol.PriceTactics
namespace MldsaGkr.Proof.Protocol

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal Classical
noncomputable section

def fitsBits (b : Nat) : Op → Bool | .work k => decide (k≤b) | _ => true

theorem Meter.discountRate {P : VerifierProgram α} {pre post L T} {b n ops R}
    (S : Spec P pre post (discounted n b) L T) (fit : Fits R ops P)
    (hb : ops.all (fitsBits b) = true) : Meter.Rate S n := by
  constructor
  intro h l hr ne hm hd
  obtain ⟨q,ha⟩ := hr.after_isSome
  obtain ⟨tail,eq,_⟩ := fit.history ha
  have pref : l.map EvOp <+: ops := ⟨tail,eq⟩
  have nonce : grindBits l ≤ b := by
    cases last : l.getLast? with
    | none => simp [grindBits,last]
    | some e =>
      cases e <;> simp only [grindBits,last,Nat.zero_le]
      rename_i k
      have present := pref.subset (List.mem_map_of_mem (f:=EvOp) (List.mem_of_getLast? last))
      exact of_decide_eq_true (List.all_eq_true.mp hb (.work k) present)
  have small := S.bound hr ne hm hd
  have hdisc : (2 : ℝ≥0∞)⁻¹ ^ b * S.V h l ≤ discounted n b := by
    apply le_trans _ small
    gcongr 1
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) nonce
  unfold discounted at hdisc
  calc
    S.V h l = (2:ℝ≥0∞)^b * ((2:ℝ≥0∞)⁻¹^b*S.V h l) := by
      rw [←mul_assoc,←ENNReal.inv_pow,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
    _ ≤ (2:ℝ≥0∞)^b * ((2:ℝ≥0∞)⁻¹^b*rawError n) := by gcongr
    _ = _ := by rw [←mul_assoc,←ENNReal.inv_pow,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]

end
end MldsaGkr.Proof.Protocol
