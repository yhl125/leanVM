import MldsaGkr.Proof.Protocol.Sampling
import MldsaGkr.Reduction.RowConstraints.Joint
import MldsaGkr.Reduction.LinearConsistency

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section

def rowLead (p : Nat) := rawError (RowConstraints.dim p + RowConstraints.batchDegree)
def linearLead (p : Nat) := rawError (LinearConsistency.drawDim p + LinearConsistency.batchDegree)

theorem rowLead_le {p : Nat} (hp : p ≤ 53) : rawError 1 + rowLead p ≤ εmsg := by
  rw [rowLead,raw_add,RowConstraints.batch_degree_value]
  apply raw_le
  unfold RowConstraints.dim
  omega

/-- A location vector and the independent batching scalar form a single challenge group. -/
def drawJoint (k : Nat) : VerifierProgram (List E × E) :=
  (sampleChallenges k).bind fun xs => .sample fun a => .ret (xs,a)

private theorem joint_escape (k : Nat) (post : List E × E → Prop) (h : List Ev) :
    escRet (fun za _ => post za) h [] (drawJoint k) =
      (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k+1) *
        ((univ.filter (fun za : (Fin k → E) × E => ¬post (List.ofFn za.1, za.2))).card : Nat) := by
  unfold escRet drawJoint
  rw [Whir.Sound.retExp_bind]
  simp only [retExp]
  rw [Whir.Sound.retExp_sampleN (fun xs => (Fintype.card E : ℝ≥0∞)⁻¹ *
    ∑ a : E, if post (xs,a) then 0 else 1)]
  rw [← mul_sum, ← mul_assoc, ← pow_succ, ← Fintype.sum_prod_type']
  congr 1
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  rintro ⟨xs,a⟩ _
  by_cases hp : post (List.ofFn xs,a) <;> simp [hp]

def jointSpec (k d : Nat) (pre : Prop) (post : List E × E → Prop)
    (small : rawError d < 1)
    (bound : pre → (univ.filter fun za : (Fin k → E) × E =>
      ¬post (List.ofFn za.1,za.2)).card ≤ d * Fintype.card E ^ k) :
    Spec (drawJoint k) (fun _ => pre) (fun za _ => post za) εmsg (rawError d) 0 := by
  have only := (samplesOnly_sampleN k).bind
    (fun xs => SamplesOnly.sample (fun a => SamplesOnly.ret (xs,a)))
  apply (Spec.ofNoMove (p := drawJoint k) (Pre := fun _ => pre) (Post := fun za _ => post za)
    (T := 0) (fun hr ha => only.noMove hr ha) small _).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl
  intro h hp
  rw [joint_escape]
  calc
    _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k+1) * ((d * Fintype.card E ^ k : Nat) : ℝ≥0∞) := by
      gcongr
      exact_mod_cast bound hp
    _ = rawError d := by
      have hc : (Fintype.card E : ℝ≥0∞)⁻¹ ^ k * (Fintype.card E : ℝ≥0∞) ^ k = 1 := by
        rw [←mul_pow, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_pow]
      rw [pow_succ, Nat.cast_mul, Nat.cast_pow, rawError, ENNReal.div_eq_inv_mul]
      calc
        _ = (Fintype.card E : ℝ≥0∞)⁻¹ * d *
          ((Fintype.card E : ℝ≥0∞)⁻¹ ^ k * (Fintype.card E : ℝ≥0∞)^k) := by ring
        _ = _ := by rw [hc,mul_one]

private def point {k : Nat} (xs : List E) (i : Fin k) := xs.getD i.val 0

@[simp] private theorem point_ofFn {k : Nat} (f : Fin k → E) :
    point (List.ofFn f) = f := by
  funext i
  simp [point, List.getD_eq_getElem?_getD, i.isLt]

set_option maxRecDepth 12000 in
def rowJointSpecAll {p : Nat} (hp : p ≤ 53) (carry : Prop) (pr : RowConstraints.Prior E p)
    (g : Stack (2^p)) :
    Spec (drawJoint (RowConstraints.dim p))
      (fun _ => carry ∨ (∃ i t, ¬ MldsaGkr.Bridge.ConstraintWiring.CubeRows g i t) ∨
        ∃ j, RowConstraints.discrepancy pr g (RowConstraints.item j) ≠ 0 ∧
          (RowConstraints.discrepancy pr g (RowConstraints.item j)).totalDegree ≤ RowConstraints.dim p)
      (fun (xs,a) _ => xs.length = RowConstraints.dim p ∧
        (carry ∨ (∑ b, MvPolynomial.eval (Sumcheck.vertex b)
          (RowConstraints.row_table_poly pr g (point xs) a)) ≠ RowConstraints.target pr a))
      εmsg (rawError (RowConstraints.dim p + RowConstraints.batchDegree)) 0 := by
  apply jointSpec
  · apply LeanVM.Protocol.EndToEnd.Sound.div_card_lt_one
    rw [RowConstraints.batch_degree_value]
    unfold RowConstraints.dim
    lia
  rintro (hc | ⟨i,t,hw⟩ | hw)
  · simp [hc]
  · have raw := RowConstraints.rowConstraints_joint_bad_le pr g i t hw
    have pos : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    rw [div_le_div_iff₀ (pow_pos pos _) pos, pow_succ, ←mul_assoc,
      mul_le_mul_iff_left₀ pos] at raw
    have count :
      (univ.filter (fun z : (Fin (RowConstraints.dim p) → E) × E =>
        (∑ b, MvPolynomial.eval (Sumcheck.vertex b)
          (RowConstraints.row_table_poly pr g z.1 z.2)) = RowConstraints.target pr z.2)).card ≤
        (RowConstraints.dim p + RowConstraints.batchDegree) * Fintype.card E ^ RowConstraints.dim p := by exact_mod_cast raw
    apply (card_le_card _).trans count
    rintro ⟨xs,a⟩ hm
    simp at hm ⊢
    exact hm.2
  · apply (card_le_card _).trans (Sumcheck.joint_coeff_bad_le (fun j => RowConstraints.discrepancy pr g (RowConstraints.item j)) hw)
    rintro ⟨xs,a⟩ hm
    simp at hm
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [RowConstraints.sum_discrepancy, sub_eq_zero]
    exact hm.2

def linearJointSpecAll {p : Nat} (hp : p ≤ 53) (carry : Prop) (g : Stack (2^p))
    (rows : LinearConsistency.Claims (LinearConsistency.SparseRow E p) p) :
    Spec (drawJoint (LinearConsistency.drawDim p))
      (fun _ => carry ∨ ∃ t, LinearConsistency.FalseTerm g (LinearConsistency.targets rows) (LinearConsistency.truths g rows) t)
      (fun (xs,a) _ => xs.length = LinearConsistency.drawDim p ∧
        (carry ∨ (LinearConsistency.combined rows (point xs) a) none ≠
          ∑ b, MvPolynomial.eval (Sumcheck.vertex b)
            (LinearConsistency.productPoly g (fun j => LinearConsistency.combined rows (point xs) a (some j)))))
      εmsg (rawError (LinearConsistency.drawDim p + LinearConsistency.batchDegree)) 0 := by
  apply jointSpec
  · apply LeanVM.Protocol.EndToEnd.Sound.div_card_lt_one
    change 20+p+684 ≤ _
    lia
  rintro (hc | hw)
  · simp [hc]
  · apply (card_le_card _).trans (LinearConsistency.linearConsistency_joint_bad_le g rows hw)
    rintro ⟨xs,a⟩ hm
    simp at hm ⊢
    exact hm.2

end
end MldsaGkr.Proof.Protocol
