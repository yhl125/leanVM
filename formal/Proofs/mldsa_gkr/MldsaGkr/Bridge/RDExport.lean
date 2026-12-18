import MldsaGkr.Rows.Rounding
import MldsaGkr.Rows.HighBits

namespace MldsaGkr.Bridge
open MldsaGkr.Rows MLDSA.Spec MLDSA.Lemmas.ZEncoding

-- Inspect once to transport a predicate on the actual wires to the accepted ports.
theorem accept_read {c : Circuit Bool} {col : Nat → Bool} {start width : Nat}
    (valid : c.accepts (wires col start width) (fun _ => True))
    {P : Ports Bool → Prop} (h : P (c.read col start).2) :
    c.accepts (wires col start width) P := by
  obtain ⟨cs, ps, res, zero, _⟩ := valid
  refine ⟨cs, ps, res, zero, ?_⟩
  cases hi : c.inspect (wires col start width) with
  | none => simp [Circuit.residuals, hi] at res
  | some pair =>
    obtain ⟨ands, zs, os⟩ := pair
    simp [Circuit.residuals, hi] at res
    rw [Program.read_of_inspect _ _ _ _ _ _ hi] at h
    rw [← res.2]
    exact h

theorem accepted_eval {c : Circuit Bool} {col : Nat → Bool} {start width : Nat}
    (valid : c.accepts (wires col start width) (fun _ => True)) :
    (∀ b ∈ c.eval.1, b = false) ∧ (c.read col start).2 = c.eval.2 :=
  (Program.exists_accepts c (fun ps => (c.read col start).2 = ps)).mp
    ⟨_, accept_read valid rfl⟩

private theorem rd_primary {col fields : Nat → Bool} (hp : ∀ b < 48, col b = fields b) :
    Rounding col = Rounding fields := by
  have hw (s w : Nat) (h : s+w ≤ 48) : wires col s w = wires fields s w := by
    apply List.map_congr_left
    intro b hb
    exact hp _ (by have := List.mem_range.mp hb; lia)
  simp only [Rounding, Gates.rd, hw 0 23 (by decide), hp 23 (by decide),
    hw 24 6 (by decide), hw 30 18 (by decide)]

theorem rd_read_accept (rows : CommittedRounding) (i : Fin k) (j : Fin n) (r t v : Nat) (h : Bool)
    (primary : ∀ b < 48, (rows i j).getLsbD b = rdColumns r h t v b)
    (valid : (Rounding (rows i j).getLsbD).accepts (wires (rows i j).getLsbD 48 141) (fun _ => True)) :
    (Rounding (rdColumns r h t v)).accepts (wires (rows i j).getLsbD 48 141)
      (fun ps => rdPort rows i j = port "digit" ps) := by
  rw [← rd_primary primary]
  exact accept_read valid rfl

private theorem value_bit (bs : List Bool) (i : Nat) : (value bs).testBit i = bs[i]! := by
  induction bs generalizing i with
  | nil => simp [value, getElem!_neg]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [value, Nat.testBit_zero]
    | succ i =>
      rw [value, Nat.testBit_succ]
      have half : (b.toNat + 2 * value bs) / 2 = value bs := by
        cases b
        · simp
        · simp; lia
      simpa [half] using ih i

theorem rd_digits_useHint (rows : CommittedRounding) (i : Fin k) (j : Fin n) (r t v : Nat) (h : Bool)
    (hr : r < 2^23) (ht : t < 64) (hv : v < 2^18)
    (primary : ∀ b < 48, (rows i j).getLsbD b = rdColumns r h t v b)
    (valid : (Rounding (rows i j).getLsbD).accepts (wires (rows i j).getLsbD 48 141) (fun _ => True)) :
    r < q ∧ ((rdDigits rows i j).toNat : Int) = UseHint h (r : Zq) := by
  obtain ⟨cs, ps, inspected, zero, digit⟩ := rd_read_accept rows i j r t v h primary valid
  have bound := ((rd_field r t v h (value (port "digit" ps)) hr ht hv).mp
    ⟨_, cs, ps, inspected, zero, rfl⟩).1
  refine ⟨bound, ?_⟩
  let w := value (rdPort rows i j)
  have canonical : (r : Zq).val = r := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt bound)
  have eq : (w : Int) = UseHint h (r : Zq) := by
    apply (rd_iff _ _ _).mp
    refine ⟨⟨t,ht⟩, ⟨v,hv⟩, wires (rows i j).getLsbD 48 141, cs, ps, ?_, zero, ?_⟩
    · simpa only [canonical] using inspected
    · exact congrArg (fun bs => (value bs : Int)) digit
  have small : w < 2^6 := by
    obtain ⟨p, ⟨hc, hh⟩, _⟩ := MLDSA.Lemmas.Rounding.useHint_unique (r : Zq) h
    have high := hc.2.2.1
    rw [hh] at eq
    change p.1 < (44 : Int) at high
    change (w : Int) = (if h then if p.2 > 0 then (p.1+1)%44 else (p.1-1)%44 else p.1) at eq
    split_ifs at eq <;> lia
  have packed : bitValue (fun b => (rdPort rows i j)[b]!) 6 = w := by
    rw [← bitValue_of_testBit w 6 small]
    apply bitValue_congr
    exact fun b _ => (value_bit _ b).symm
  simpa only [rdDigits, BitVec.toNat_ofNat, packed, Nat.mod_eq_of_lt small] using eq

end MldsaGkr.Bridge
