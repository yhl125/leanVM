import MldsaGkr.Bridge.SignatureHash.Blocks

namespace MldsaGkr.Bridge.SamplerStreams
open MLDSA.Spec SignatureHash

/-- Both sampler seeds, including the domain suffix, fit in one absorb block. -/
theorem single_init (rate : Nat) (m : Message) (a : KeccakState)
    (fits : m.size+6 < 8*rate)
    (data : ∀ (l : Fin 25) (z : Fin 64), let t := 64*l.val+z.val
      bit a[l.val] z = if t < m.size then m[t]! else
        decide (t < m.size+5 ∨ t+1 = 8*rate)) :
    shakeInit rate m = ⟨keccakF1600 a, rate, 0⟩ := by
  let R := 8*rate
  have pos : 0 < R := by unfold R; lia
  have size : (padded m R).size = R := by
    rw [padded_size, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by unfold R; lia)]
    unfold R
    lia
  have eq : absorb (Vector.replicate 25 0) (fun t => (padded m R)[t]!) R = a := by
    apply state_ext
    intro l z
    rw [fold_bits, data l z]
    simp only [Vector.getElem_replicate, bit, UInt64.toNat_zero, Nat.zero_testBit, Bool.false_xor]
    by_cases h : 64*l.val+z.val < R
    · rw [ite_eq_left h, padded_bit _ _ (by rw [size]; exact h), size]
    · unfold R at h
      simp [R, h, show ¬ 64*l.val+z.val < m.size by lia,
        show ¬ 64*l.val+z.val < m.size+5 by lia, show 64*l.val+z.val+1 ≠ 8*rate by lia]
  rw [init_eq]
  dsimp only
  rw [size, Nat.div_self pos]
  simp only [List.range_one, List.foldl_cons, List.foldl_nil,
    step, Nat.mul_zero, Nat.zero_add]
  rw [eq]

end MldsaGkr.Bridge.SamplerStreams
