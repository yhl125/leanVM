import LeanVM.Protocol.Compile.Rom.Complete
import LeanVM.Protocol.Rpm.Duplex

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

-- The exact nine-lane denominator in Compile/Rom/Encoding.sum_capOf_div_le.
theorem capacity_mass (c : Fin 9 → UInt64) :
    (∑ u : KeccakState, ind (capOf u = c)) / Fintype.card KeccakState ≤ 1 / 2 ^ 576 := by
  have h := sum_snd_div capEquiv fun c' ↦ ind (c' = c)
  simp only [capEquiv_snd] at h
  rw [h, Fintype.card_fun, Fintype.card_fin, card_uint64, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (sum_ind_le_one fun _ _ h h' ↦ h.trans h'.symm) _

-- Include zero once for the seed input. Only first replies enter the log.
def seen (l : Log) : List (Fin 9 → UInt64) := 0 :: (fOuts l).map capOf

def Clean (l : Log) : Prop := (seen l).Nodup

variable {l : Log} {x u : KeccakState}

theorem seen_append (l : Log) (x u : KeccakState) :
    seen (l ++ [.inr (x,u)]) = seen l ++ [capOf u] := by
  simp [seen, fOuts]

theorem clean_append :
    Clean (l ++ [.inr (x,u)]) ↔ Clean l ∧ capOf u ∉ seen l := by
  rw [Clean, seen_append, List.nodup_append_comm, List.singleton_append, List.nodup_cons, and_comm]
  rfl

theorem Clean.prefix {l' : Log} (h : Clean l') (hp : l <+: l') : Clean l := by
  obtain ⟨r, rfl⟩ := hp
  have he : seen (l ++ r) = seen l ++ (fOuts r).map capOf := by simp [seen,fOuts]
  rw [Clean, he] at h
  exact (List.nodup_append.mp h).1

-- The union is over earlier *answers* plus zero. Input capacities are already in that list.
theorem collision_step :
    LogStepAt (fun l : Log ↦ ind (¬ Clean l)) (fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) / 2 ^ 576) := by
  constructor
  · intro l x _
    apply avg_le_of_le
    intro v
    have he : seen (l ++ [.inl (x,v)]) = seen l := by simp [seen,fOuts]
    simp only [Clean,he]
    exact le_self_add
  intro l t _
  have hc : (seen l).length ≤ l.length + 1 := by
    have := length_leftOf_add_rightOf l
    simp only [seen, fOuts, List.length_cons, List.length_map]
    omega
  have hpt (u : KeccakState) : ind (¬ Clean (l ++ [.inr (t,u)])) ≤
      ind (¬ Clean l) + ((seen l).map fun c ↦ ind (capOf u = c)).sum := by
    refine le_trans (ind_mono ?_) ((ind_or_le _ _).trans (add_le_add le_rfl
      (ind_exists_le (seen l) (fun c ↦ capOf u = c))))
    simp [clean_append, or_iff_not_imp_left]
  calc
    _ ≤ (∑ u, (ind (¬ Clean l) + ((seen l).map fun c ↦ ind (capOf u = c)).sum)) /
        Fintype.card KeccakState := by gcongr with u; exact hpt u
    _ = (∑ _ : KeccakState, ind (¬ Clean l)) / Fintype.card KeccakState +
        ((seen l).map fun c ↦ (∑ u, ind (capOf u = c)) / Fintype.card KeccakState).sum := by
      rw [Finset.sum_add_distrib, ENNReal.add_div, sum_list_sum_comm]
      simp only [div_eq_mul_inv, List.sum_map_mul_right]
    _ ≤ ind (¬ Clean l) + (seen l).length * (1 / (2 : ℝ≥0∞) ^ 576) :=
      add_le_add (avg_le_of_le fun _ ↦ le_rfl) (list_sum_le _ _ _ fun c _ ↦ capacity_mass c)
    _ ≤ _ := by dsimp only; rw [← mul_div_assoc, mul_one]; gcongr

theorem collision_bound {α : Type} (X : OracleComp KeccakCalls α)
    {q : ℕ} (hq : X.IsTotalQueryBound q) :
    Pr{let z ← (simulateQ loggedRO X).run []}[¬ Clean z.2] ≤ (q : ℝ≥0∞)^2 / 2^576 := by
  refine (prEvent_run_loggedRO_le_of_freshStepAt collision_step X q hq []
    (fun _ l ↦ ¬ Clean l) (fun _ _ h ↦ le_of_eq (ind_of h).symm)).trans ?_
  rw [ind_of_not (not_not.mpr (show Clean [] by simp [Clean,seen,fOuts])), zero_add]
  calc
    _ ≤ ∑ _ ∈ Finset.range q, (q : ℝ≥0∞) / 2^576 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [List.length_nil, zero_add]
      gcongr
      exact Finset.mem_range.mp hi
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc, sq]

end MldsaGkr.Prover.Coins
