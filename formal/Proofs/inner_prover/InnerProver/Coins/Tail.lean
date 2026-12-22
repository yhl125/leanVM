import LeanVM.Protocol.Compile.Rom.Complete

namespace MldsaGkr.Prover.Coins
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {b f : ℕ}

-- All old terms have nonpositive expected change, even for a fresh trial at an old key.
theorem old_step (hb : b ≤ 64) (hf : f ≤ 2^64) {l : Log} {t : KeccakState}
    (ht : lookF l t = none) (he : ∀ u, keys f (l ++ [.inr (t,u)]) = keys f l) :
    (∑ u, powPot b f (l ++ [.inr (t,u)])) / Fintype.card KeccakState ≤ powPot b f l := by
  simp only [powPot, he]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [← div_eq_mul_inv]
  by_cases h : ∃ n < f, t = nonceInput k.1 k.2 n
  · obtain ⟨n,hn,rfl⟩ := h
    obtain ⟨_,_,hk'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hk)
    obtain ⟨_,hok,_,_⟩ := keyOf_spec hk'
    exact powTerm_step hb hf hok hn ht
  · exact avg_le_of_le fun u ↦ le_of_eq (powTerm_append_of_ne fun n hn ↦
      lookF_append_inr_of_ne (fun e ↦ h ⟨n,hn,e.symm⟩) u)

-- Kill the potential above m keys. The terminal event counts only logs with at most m keys.
noncomputable def reserve (b f m : ℕ) (l : Log) : ℝ≥0∞ :=
  if (keys f l).card ≤ m then powPot b f l + ↑(m - (keys f l).card) * missProb b ^ f else 0

theorem reserve_step (hb : b ≤ 64) (hf : f ≤ 2^64) (m : ℕ) :
    LogFreshStepBound (reserve b f m) 0 := by
  classical
  rw [logFreshStepBound_iff]
  refine ⟨fun l x _ ↦ ?_, fun l t ht ↦ ?_⟩
  · apply avg_le_of_le
    intro u
    have he : keys f (l ++ [.inl (x,u)]) = keys f l := by simp [keys, fIns_append_inl]
    simp only [reserve, he, powPot_append_inl, add_zero, le_refl]
  · rw [add_zero]
    have fresh : lookF l t = none := (lookR_eq_none_iff l t).mpr ht
    have step : (∀ u, keys f (l ++ [.inr (t,u)]) = keys f l) ∨
        (∀ u, (keys f (l ++ [.inr (t,u)])).card = (keys f l).card + 1) := by
      cases h : keyOf f t with
      | none => exact Or.inl fun u ↦ by ext; simp [keys, fIns_append_inr, h]
      | some k =>
        have e : ∀ u, keys f (l ++ [.inr (t,u)]) = insert k (keys f l) := by
          intro u; ext; simp [keys, fIns_append_inr, h, eq_comm]
        by_cases hk : k ∈ keys f l
        · exact Or.inl fun u ↦ (e u).trans (Finset.insert_eq_of_mem hk)
        · exact Or.inr fun u ↦ by rw [e, Finset.card_insert_of_notMem hk]
    rcases step with same | new
    · unfold reserve
      simp only [same]
      split
      · rw [Finset.sum_add_distrib, ENNReal.add_div]
        exact add_le_add (old_step hb hf fresh same) (avg_le_of_le fun _ ↦ le_rfl)
      · simp
    · unfold reserve
      simp only [new]
      by_cases hm : (keys f l).card + 1 ≤ m
      · simp only [hm, show (keys f l).card ≤ m by omega, ↓reduceIte]
        rw [Finset.sum_add_distrib, ENNReal.add_div,
          show m - (keys f l).card = m - ((keys f l).card + 1) + 1 by omega,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ (missProb b ^ f), ← add_assoc]
        exact add_le_add (powPot_stepF hb hf fresh) (avg_le_of_le fun _ ↦ le_rfl)
      · simp [hm]

end MldsaGkr.Prover.Coins
