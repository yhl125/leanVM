import MldsaGkr.Proof.Protocol.GadgetMoves
import MldsaGkr.Proof.Protocol.Physical.FamilyNet
import MldsaGkr.Proof.Protocol.Physical.Joint
import MldsaGkr.Proof.Protocol.Physical.Sampling

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section
set_option maxRecDepth 8192

open Verifier.Sets (Kind)
open Family (live)

abbrev instanceBits (p : Nat) (f : Kind) := 4+High p f.extra
abbrev startBits (p : Nat) (f : Kind) := instanceBits p f + Nat.clog 2 (live f)

def gadgetStartSpecAll (f : Kind) {p : Nat} (hp : 4+p ≤ 23) (carry : Prop)
    (a : TerminalDraw.Table E (instanceBits p f) (Nat.clog 2 (live f))) :
    Spec (sampleChallenges (startBits p f))
      (fun _ => carry ∨ ∃ b j, a b j ≠ TerminalDraw.prescribed (live f) b j)
      (fun xs _ => xs.length = startBits p f ∧ (carry ∨
        let pt := fun i : Fin (startBits p f) => xs.getD i 0
        MvPolynomial.eval pt (TerminalDraw.mle a) ≠
          TerminalDraw.publicValue (k := instanceBits p f) (t := Nat.clog 2 (live f)) (live f) pt))
      εmsg (rawError (startBits p f)) 0 := by
  let k := startBits p f
  let good := fun xs : List E => xs.length = k ∧ (carry ∨
    let pt := fun i : Fin k => xs.getD i 0
    MvPolynomial.eval pt (TerminalDraw.mle a) ≠
      TerminalDraw.publicValue (k := instanceBits p f) (t := Nat.clog 2 (live f)) (live f) pt)
  have pos : (0 : ℝ≥0∞) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have small : rawError k < 1 := by
    apply LeanVM.Protocol.EndToEnd.Sound.div_card_lt_one
    unfold k startBits instanceBits High
    delta Kind.extra
    cases f <;> simp only [live,
      show Nat.clog 2 74 = 7 by decide,show Nat.clog 2 51 = 6 by decide] <;> omega
  apply (Spec.ofNoMove (p := sampleChallenges k) (Post := fun xs _ => good xs) (T := 0)
    (fun hr ha => (samplesOnly_sampleN k).noMove hr ha) small _).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp [k]) le_rfl
  intro h hw
  unfold escRet
  rw [Whir.Sound.retExp_sampleN]
  have val (z : Fin k → E) : (fun i : Fin k => (List.ofFn z).getD i 0) = z := by
    funext i; simp [List.getD_eq_getElem?_getD, i.isLt]
  simp only [good, List.length_ofFn, true_and, val]
  rcases hw with hc | bad
  · simp [hc]
  · have raw := TerminalDraw.bad_terminal_draws_le (live f) a bad
    let N := (univ.filter (fun z : Fin k → E => MvPolynomial.eval z (TerminalDraw.mle a) =
      TerminalDraw.publicValue (k := instanceBits p f) (t := Nat.clog 2 (live f)) (live f) z)).card
    have cp : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    have bound : N * Fintype.card E ≤ k * Fintype.card E ^ k := by
      exact_mod_cast (div_le_div_iff₀ (pow_pos cp _) cp).mp raw
    have sum_le : (∑ z : Fin k → E, if carry ∨ MvPolynomial.eval z (TerminalDraw.mle a) ≠
        TerminalDraw.publicValue (k := instanceBits p f) (t := Nat.clog 2 (live f)) (live f) z
        then (0 : ℝ≥0∞) else 1) ≤ N := by
      unfold N
      rw [card_filter, Nat.cast_sum]
      apply sum_le_sum
      intro z _
      split_ifs <;> simp_all
    calc
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ k * N := by gcongr
      _ ≤ rawError k := by
        have hc : (Fintype.card E : NNReal) ≠ 0 := by simp
        have real : (N : NNReal) / (Fintype.card E : NNReal) ^ k ≤ k / (Fintype.card E : NNReal) := by
          apply (div_le_div_iff₀ (pow_pos (pos_iff_ne_zero.mpr hc) _) (pos_iff_ne_zero.mpr hc)).mpr
          exact_mod_cast bound
        rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
        simpa only [ENNReal.coe_div hc, ENNReal.coe_div (pow_ne_zero _ hc), ENNReal.coe_pow,
          ENNReal.coe_natCast, rawError] using ENNReal.coe_le_coe.mpr real

namespace Shared
alias gadgetPackSpec := MldsaGkr.Proof.Protocol.gadgetPackSpec
alias gadgetPositionSpec := MldsaGkr.Proof.Protocol.gadgetPositionSpec
alias gadgetOperandSpec := MldsaGkr.Proof.Protocol.gadgetOperandSpec
alias gadgetEmbeddingSpec := MldsaGkr.Proof.Protocol.gadgetEmbeddingSpec
end Shared
end
end MldsaGkr.Proof.Protocol.Physical
