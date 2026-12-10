import MldsaGkr.Proof.Opening.LevelPrices

namespace MldsaGkr.Proof.Opening

open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

theorem query_le (P : LevelCode) (t batch N : Nat)
    (hc : (P.A-1)^t * 2^128 ≤ (N-batch) * P.n^t) (hb : batch ≤ N) :
    eQuery P t + rawError batch ≤ rawError N := by
  have hg : eQuery P t ≤ rawError (N-batch) := by
    have powers (a b : ENNReal) : (a/b)^t = a^t/b^t := by simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
    have move (a b c : ENNReal) : a/b*c = a*c/b := by simp only [div_eq_mul_inv]; ac_rfl
    rw [eQuery, powers, ← Nat.cast_pow, ← Nat.cast_pow, rawError]
    have hd : (P.n ^ t : Nat) ≠ 0 := by positivity
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hd) (by simp), move,
      ENNReal.le_div_iff_mul_le (.inl (by simp [Fintype.card_ne_zero])) (.inl (by simp))]
    rw [card_E]
    exact_mod_cast hc
  calc
    _ ≤ rawError (N-batch) + rawError batch := add_le_add_left hg _
    _ = _ := by rw [rawError, rawError, rawError, ENNReal.div_add_div_same, ← Nat.cast_add,
                      Nat.sub_add_cancel hb]

private theorem castN {P Q : LevelCode} {ε : ENNReal} (h : P = Q)
    (e : RoundBounds P ε = RoundBounds Q ε) (s : RoundBounds Q ε) (j : Nat) :
    (e.mpr s).N j = s.N j := by subst Q; rfl

theorem fold_of_code (lv : Params.Lv) {hl ha} (j : Nat) :
    ((Params.roundBoundsOf lv hl ha).N j : ENNReal) / Fintype.card E ^ 2 ≤
      rawError AffineCombiner.foldBudget := by
  obtain ⟨κ, R, k, A, rs⟩ := lv
  by_cases h : κ+R ≤ 64 ∧ 1 ≤ R
  · rw [Params.roundBoundsOf, dite_eq_left h, castN (Params.mkCode_eq h)]
    exact Params.budget_div_card_sq.le
  · rw [Params.roundBoundsOf, dite_eq_right h, castN (by simp [Params.mkCode, h])]
    simp [Params.roundBoundsJunk]

end MldsaGkr.Proof.Opening
