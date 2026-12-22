import MldsaGkr.Bridge.BallCells

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Bridge.BallPrefix MldsaGkr.Bridge.BallCells

def cell (x : ℤ) : Bool × Bool := (decide (x = 1), decide (x = -1))
def occupied (x : ℤ) : Nat := if x = 0 then 0 else 1
def weight (p : IntPoly) := ∑ k : Fin n, occupied (p.get k)

/-- F05 reads the least-significant positive bit and the ten high negative bits. -/
theorem sb_word {x : ℤ} {b : Bool × Bool} (enc : Encodes x b) :
    MLDSA.Lemmas.ZEncoding.bitValue (inputBit b) 23 = (x : Zq).val := by
  cases enc <;> decide +kernel

private theorem swap_weight (p : IntPoly) (i j : Fin n) (s : ℤ) (hs : s ≠ 0)
    (empty : p.get i = 0) : weight (signedSwap p i j s) = weight p + 1 := by
  have each (k : Fin n) :
      occupied ((signedSwap p i j s).get k) =
      occupied (p.get (Equiv.swap i j k)) + (if k = j then 1 else 0) := by
    rw [show (signedSwap p i j s).get k = _ from signedSwap_cell p i j s k]
    by_cases selected : k = j
    · subst k; simp [empty, occupied, hs]
    by_cases copied : k = i
    · subst k
      simp [show j.val ≠ i.val from fun e => selected (Fin.ext e.symm), selected, Vector.get]
    · simp [Equiv.swap_apply_of_ne_of_ne copied selected, selected,
        show j.val ≠ k.val from fun e => selected (Fin.ext e.symm),
        show i.val ≠ k.val from fun e => copied (Fin.ext e.symm), Vector.get]
  simp only [weight, each, Finset.sum_add_distrib, Equiv.sum_comp (Equiv.swap i j) (fun k => occupied (p.get k))]
  simp

private theorem sb_invariant (bits : Message) (bytes : List UInt8) (t : Fin 40) (out : State)
    (done : traceAt bits bytes t = some out) :
    weight out.coeffs = t.val ∧
    (∀ k, Encodes (out.coeffs.get k) (cell (out.coeffs.get k))) ∧
    ∀ k : Fin n, 217+t.val ≤ k.val → out.coeffs.get k = 0 := by
  induction t using Fin.induction generalizing out with
  | zero =>
    rw [traceAt_zero] at done
    cases done
    simpa [weight, occupied, Vector.get, cell] using (fun _ : Fin n => Encodes.zero)
  | succ t ih =>
    rw [traceAt_succ] at done
    obtain ⟨st, prev, step⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨w, enc, empty⟩ := ih st prev
    let i : Fin n := ⟨217+t.val, by change _ < 256; omega⟩
    let off := firstOffset st.remaining i
    by_cases hit : off < st.remaining.length
    · have bound : st.remaining[off]!.toNat ≤ i.val := by
        rw [getElem!_pos st.remaining off hit]
        exact of_decide_eq_true (List.findIdx_getElem (w := hit))
      let j : Fin n := ⟨st.remaining[off]!.toNat, lt_of_le_of_lt bound i.isLt⟩
      change place bits st i = some out at step
      simp only [place, show firstOffset st.remaining i < _ from hit, ↓reduceIte, Option.some.injEq] at step
      subst out
      change weight (signedSwap st.coeffs i j (signAt bits i)) = _ ∧ _
      refine ⟨(swap_weight _ i j _ (by simp [signAt]; split <;> decide) (empty i (by rfl))).trans
        (congrArg (·+1) w), ?_, ?_⟩
      · intro k
        change Encodes (signedSwap st.coeffs i j (signAt bits i))[k.val]
          (cell (signedSwap st.coeffs i j (signAt bits i))[k.val])
        rw [signedSwap_cell]
        split
        · unfold signAt; split
          · exact Encodes.neg
          · exact Encodes.pos
        · split
          · rw [getElem!_pos st.coeffs j.val j.isLt]; exact enc j
          · exact enc k
      · intro k hk
        change (signedSwap st.coeffs i j (signAt bits i))[k.val] = _
        have hi : i.val < k.val := by change 217+(t.val+1) ≤ k.val at hk; dsimp [i]; omega
        have hj : j.val < k.val := lt_of_le_of_lt bound hi
        rw [signedSwap_cell, ite_eq_right (Nat.ne_of_lt hj), ite_eq_right (Nat.ne_of_lt hi)]
        exact empty k (Nat.le_of_lt hi)
    · simp [place, show ¬firstOffset st.remaining (217+t.val) < _ from hit] at step

theorem sb_ok (bits : Message) (bytes : List UInt8) (t : Fin 40) (out : State)
    (done : traceAt bits bytes t = some out) :
    weight out.coeffs = t.val ∧ ∀ k, Encodes (out.coeffs.get k) (cell (out.coeffs.get k)) :=
  ⟨(sb_invariant bits bytes t out done).1, (sb_invariant bits bytes t out done).2.1⟩

end MldsaGkr.Prover.Values
