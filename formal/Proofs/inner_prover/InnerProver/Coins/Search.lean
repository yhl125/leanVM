import InnerProver.Coins.Trials

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open LeanVM.Prover (searchM)

noncomputable def mass : ℝ≥0∞ := 1 / 2 ^ 192

-- Pay immediately for the next sample, otherwise keep the same marginal bound.
noncomputable def charge (i : ℕ) (c : E) : ℝ≥0∞ :=
  if i = 0 then ind (c = 0) else mass

theorem charge_avg (i : ℕ) : (∑ c, charge i c) / Fintype.card E ≤ mass := by
  by_cases hi : i = 0
  · simp only [charge,hi,↓reduceIte,mass,card_E,Nat.cast_pow,Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (sum_ind_le_one fun _ _ h h' ↦ h.trans h'.symm) _
  · exact avg_le_of_le fun c ↦ by rw [charge,ite_eq_right hi]

-- Lane 3 contributes by XOR to the challenge. Use the joint law at the pass,
-- before dropping collisions, and pay the full remaining bound on a retry.
noncomputable def trialCharge (bits i : ℕ) (u : KeccakState) : ℝ≥0∞ :=
  ind (passK bits u = true) * charge i (challengeOf u) + ind (passK bits u = false) * mass

theorem trial_avg {bits : ℕ} (hb : bits ≤ 64) (i : ℕ) :
    (∑ u, trialCharge bits i u) / Fintype.card KeccakState ≤ mass := by
  have miss : (∑ u, ind (passK bits u = false) * mass) / Fintype.card KeccakState =
      missProb bits * mass := by
    rw [← Finset.sum_mul, ← avg_missProb_eq hb, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  simp only [trialCharge, Finset.sum_add_distrib, ENNReal.add_div, miss]
  unfold passK
  rw [sum_powOk_mul_challengeOf_div, sum_powOk_lane_div_eq hb]
  have hle : (2 : ℝ≥0∞)⁻¹ ^ bits ≤ 1 :=
    pow_le_one₀ bot_le (ENNReal.inv_le_one.mpr (by norm_num))
  calc
    _ ≤ 2⁻¹ ^ bits * mass + missProb bits * mass := by gcongr; exact charge_avg _
    _ = _ := by rw [← add_mul,missProb,add_tsub_cancel_of_le hle,one_mul]

-- A scan may stop early, fail entirely, or reuse the full-buffer flush many times.
-- The continuation sees the actual reabsorbed winner with its saved challenge.
theorem live_search {α : Type} {l : Log} {sp : Sponge} {bits n f : ℕ} (hb : bits ≤ 64)
    (hf : n + f ≤ 2^64) (i : ℕ)
    (start : (ProverSp sp ∧ Origin l sp.state) ∨ ∃ κ, Scanning sp n l κ)
    (stop : OracleComp KeccakCalls α) (next : E → Sponge → OracleComp KeccakCalls α)
    (e : α → Prop) (empty : ∀ l', live stop l' e ≤ mass)
    (win : ∀ x l' u, Origin l' u → live (next x (reply u).2) l' e ≤ charge i (challengeOf u)) :
    live (searchM callKeccakF1600 bits sp n f >>= fun
      | none => stop
      | some x => absorbNonce callKeccakF1600 sp x >>= fun r ↦ next x r.2) l e ≤ mass := by
  induction f generalizing l n with
  | zero => rw [searchM,pure_bind]; exact empty _
  | succ f ih =>
    rw [searchM,bind_assoc]
    refine live_trial (by omega) start _ (trial_avg hb i) fun l' u ho ha replay ↦ ?_
    change live ((if passK bits u then pure (some (nonceOf n)) else
      searchM callKeccakF1600 bits sp (n+1) f) >>= _) _ _ ≤ _
    cases hp : passK bits u with
    | false =>
      simp only [trialCharge,hp,Bool.false_eq_true,↓reduceIte,ind_of_not (not_false),
        ind_of True.intro,zero_mul,one_mul,zero_add]
      exact ih (by omega) (Or.inr ha)
    | true =>
      simp only [trialCharge,hp,Bool.true_eq_false,↓reduceIte,ind_of_not (not_false),
        ind_of True.intro,zero_mul,one_mul,add_zero,pure_bind]
      rw [replay]
      exact win _ _ _ ho

end MldsaGkr.Prover.Coins
