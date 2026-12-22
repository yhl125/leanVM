import MLDSA.Spec.Verify
import MldsaGkr.Rows.Rounding

namespace MldsaGkr.Prover.Values
open MLDSA.Spec

scoped instance : NeZero q := ⟨by decide⟩

structure Butterfly where
  t : Nat
  plus : Nat
  minus : Nat
  quotient : Nat
  ep : Bool
  em : Bool
deriving Repr

def butterfly (ζ a b : Nat) : Butterfly :=
  let t := ζ*b % q
  ⟨t, (a+t)%q, (q+a-t)%q, (ζ*b+a)/q, decide (q ≤ a+t), decide (a<t)⟩

def Butterfly.OK (v : Butterfly) (ζ a b : Nat) : Prop :=
  v.t < q ∧ v.plus < q ∧ v.minus < q ∧ v.quotient ≤ q-1 ∧
  q-1 < 2^24 ∧ q ≤ 2^23 ∧ v.ep.toNat ≤ 1 ∧ v.em.toNat ≤ 1 ∧
  (ζ : ℤ)*b+a-v.plus = (v.quotient : ℤ)*q ∧
  2*(a : ℤ)-v.plus-v.minus = ((v.ep.toNat : ℤ)-v.em.toNat)*q
deriving Decidable

theorem butterfly_step {ζ a b : Nat} (hz : ζ < q) (ha : a < q) (hb : b < q) :
    (butterfly ζ a b).OK ζ a b := by
  have prod := Nat.mul_le_mul (show ζ ≤ 8380416 by change ζ < 8380417 at hz; omega)
    (show b ≤ 8380416 by change b < 8380417 at hb; omega)
  change a < 8380417 at ha
  simp only [Butterfly.OK, butterfly, q, ← Nat.cast_mul]
  generalize ζ*b = p at *
  by_cases carry : 8380417 ≤ a + p % 8380417 <;> by_cases borrow : a < p % 8380417 <;>
    simp only [carry, borrow, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

structure Pointwise where
  S : ℤ
  Y : Nat
  K : ℤ
deriving Repr

def pointwise (A Z : Fin 4 → Nat) (C T : Nat) : Pointwise :=
  let s := ((∑ j, A j * Z j : Nat) : ℤ) - (C*T : Nat)
  ⟨s, (s % q).toNat, (q : ℤ) + s/q⟩

def Pointwise.OK (v : Pointwise) : Prop :=
  1 ≤ v.K ∧ v.K ≤ 5*(q : ℤ)-8 ∧ 5*(q : ℤ)-8 = 41902077 ∧
  41902077 < (2:ℤ)^26 ∧ v.Y < q ∧ v.S-v.Y-(v.K-q)*q = 0
deriving Decidable

theorem pointwise_ok (A Z : Fin 4 → Nat) (C T : Nat) (ha : ∀ j, A j < q)
    (hz : ∀ j, Z j < q) (hc : C < q) (ht : T < q) : (pointwise A Z C T).OK := by
  have bound (x y : Nat) (hx : x < q) (hy : y < q) : x*y ≤ 8380416*8380416 := by
    unfold q at *
    exact Nat.mul_le_mul (by omega) (by omega)
  have sumBound : ∑ j, A j * Z j ≤ ∑ _ : Fin 4, 8380416*8380416 :=
    Finset.sum_le_sum fun j _ => bound _ _ (ha j) (hz j)
  simp at sumBound
  have ct := bound _ _ hc ht
  simp only [Pointwise.OK, pointwise, q]
  omega

theorem pointwise_extremes :
    (pointwise (fun _ => 0) (fun _ => 0) (q-1) (q-1)).K = 1 ∧
    (pointwise (fun _ => q-1) (fun _ => q-1) 0 0).K = 5*(q:ℤ)-8 := by decide +kernel

def rd (r : Nat) := ((r+γ₂-1)/(2*γ₂), (r+γ₂-1)%(2*γ₂))

theorem rd_ok (r : Zq) (hint : Bool) :
    r.val+γ₂-1 = 2*γ₂*(rd r.val).1+(rd r.val).2 ∧
    (rd r.val).1 ≤ 44 ∧ (rd r.val).2 < 2*γ₂ ∧
    MldsaGkr.Rows.RDRow r hint (UseHint hint r) ∧
    (r.val = q-1 → (rd r.val).1 = 44 ∧ Decompose r = (0,-1)) ∧
    ((Decompose r).1 = 43 → 0 < (Decompose r).2 → UseHint true r = 0) ∧
    ((Decompose r).1 = 0 → (Decompose r).2 ≤ 0 → UseHint true r = 43) ∧
    ((Decompose r).2 = 0 → UseHint true r = ((Decompose r).1-1)%44) := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  refine ⟨?_, ?_, ?_, (MldsaGkr.Rows.rd_iff ..).2 rfl, ?_, ?_, ?_, ?_⟩
  · simp only [rd, γ₂]; omega
  · simp only [rd, γ₂]; omega
  · exact Nat.mod_lt _ (by decide)
  · intro eq
    rw [show r = (8380416 : Zq) from ZMod.val_injective q eq]
    decide +kernel
  all_goals simp only [UseHint, ite_true, show m = 44 by decide]; split <;> omega

theorem top_interval (r : Zq) (top : (rd r.val).1 = 44) :
    8285185 ≤ r.val ∧ r.val ≤ q-1 ∧ Decompose r = (0, (r.val : ℤ) - q) ∧
    UseHint true r = 43 := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  simp only [rd, γ₂] at top
  unfold UseHint Decompose centeredMod
  generalize r.val = x at *
  norm_num [q, γ₂, m]
  split_ifs <;> simp_all <;> omega

/-- The accepted rounding row uses these particular division words. -/
theorem rd_witness (r : Zq) (h : Bool) :
    ∃ aux, (MldsaGkr.Rows.Rounding (MldsaGkr.Rows.rdColumns r.val h (rd r.val).1 (rd r.val).2)).accepts aux fun ps =>
      UseHint h r = (MldsaGkr.Rows.value (MldsaGkr.Rows.port "digit" ps) : ℤ) := by
  obtain ⟨t,v,aux,ok⟩ := (MldsaGkr.Rows.rd_iff r h _).2 rfl
  have hr : r.val < 8380417 := ZMod.val_lt r
  have fields := (MldsaGkr.Rows.rd_field r.val t v h _ (by omega) t.isLt v.isLt).mp ⟨aux,ok⟩
  obtain ⟨_, eq, lt, _⟩ := fields
  have ht : (rd r.val).1 = t.val := by simp only [rd, γ₂]; omega
  have hv : (rd r.val).2 = v.val := by simp only [rd, γ₂]; omega
  rw [ht,hv]; exact ⟨aux,ok⟩

def zd (z : ℤ) : ℤ :=
  let f := (γ₁ : ℤ)-z
  let u := (q : ℤ)+γ₁-f
  if u ≥ q then u-q else u

theorem zd_ok (z : ℤ) (bound : |z| ≤ 130993) :
    79 ≤ (γ₁ : ℤ)-z ∧ (γ₁ : ℤ)-z ≤ 262065 ∧
    zd z = z % q ∧ 0 ≤ zd z ∧ zd z < q := by
  rw [abs_le] at bound
  simp only [zd, γ₁, q]
  split_ifs <;> omega

theorem t1_ok (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ 1023) :
    0 ≤ 2^13*x ∧ 2^13*x ≤ (q:ℤ)-1 := by unfold q; omega

end MldsaGkr.Prover.Values
