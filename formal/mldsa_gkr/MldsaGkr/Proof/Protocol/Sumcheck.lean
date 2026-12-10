import MldsaGkr.Proof.Protocol.PlainRounds

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction TerminalDraw Sumcheck
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section

/-- The remaining Boolean sum after a prefix of the verifier's sumcheck challenges. -/
def remaining {v : Nat} (A : MvPolynomial (Fin v) E) (xs : List E) (k : Nat) : E :=
  ∑ b : Bits k, MvPolynomial.eval (fun j => (xs ++ List.ofFn (vertex b)).getD j 0) A

private theorem vertex_cons {n : Nat} (b : Bool) (bs : Bits n) :
    List.ofFn (vertex (F := E) (Fin.cons b bs)) =
      (if b then 1 else 0) :: List.ofFn (vertex bs) := by
  rw [List.ofFn_succ]
  rfl

theorem remaining_succ {v : Nat} (A : MvPolynomial (Fin v) E) (xs : List E) (k : Nat) :
    remaining A xs (k+1) = remaining A (xs ++ [0]) k + remaining A (xs ++ [1]) k := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
  unfold remaining
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.consEquiv_apply, vertex_cons, ite_true, Bool.false_eq_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  ac_rfl

theorem remaining_round {v : Nat} (A : MvPolynomial (Fin v) E) (xs : List E)
    (i : Fin v) (hi : xs.length = i.val) (r : E) :
    (RowConstraints.honestRound A i (fun j => xs.getD j.val 0)).eval r =
      remaining A (xs ++ [r]) (v - (i.val+1)) := by
  rw [RowConstraints.honest_round_eval, remaining]
  apply sum_congr rfl
  intro b _
  apply congrArg (fun pt : Fin v → E => MvPolynomial.eval pt A)
  funext j
  by_cases lt : j.val < i.val
  · have ne : j ≠ i := Fin.ne_of_lt lt
    rw [Function.update_of_ne ne]
    simp [RowConstraints.roundBase, lt, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hi.symm ▸ lt)]
  · by_cases eq : j = i
    · subst j
      simp [List.append_assoc, List.getD_eq_getElem?_getD, hi]
    · have gt : i.val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (Ne.symm (Fin.val_ne_of_ne eq))
      have hj : j.val - (i.val+1) < v - (i.val+1) := by have := j.isLt; lia
      rw [Function.update_of_ne eq]
      simp [RowConstraints.roundBase, lt, gt, List.getD_eq_getElem?_getD, List.getElem?_append_right,
        hi, Nat.le_of_lt gt, show j.val-i.val = (j.val-(i.val+1))+1 by lia, hj]

theorem remaining_zero {v : Nat} (A : MvPolynomial (Fin v) E) (xs : List E) :
    remaining A xs 0 = MvPolynomial.eval (fun j : Fin v => xs.getD j.val 0) A := by
  simp [remaining, TerminalDraw.Bits]

theorem remaining_start {v : Nat} (A : MvPolynomial (Fin v) E) :
    remaining A [] v = ∑ b, MvPolynomial.eval (vertex b) A := by
  unfold remaining
  apply sum_congr rfl
  intro b _
  apply congrArg (fun pt : Fin v → E => MvPolynomial.eval pt A)
  funext j
  simp [List.getD_eq_getElem?_getD, j.isLt]

private def plainRounds {v : Nat} (A : MvPolynomial (Fin v) E) (carry : Prop) (extra : Nat)
    (hg : grindingBits (extra+2) = 0) (d : Nat) (hd : MldsaGkr.Verifier.rawError d ≤ εmsg)
    (round : ∀ (i : Fin v) (pre : Fin i.val → E) (c a : E) (bs : List E), bs.length = extra+1 →
      let Q := RowConstraints.honestRound A i pre
      Spec sampleChallenge (fun _ => carry ∨ c ≠ Q.eval 0 + Q.eval 1)
        (fun r _ => carry ∨ polyEval (a :: (c + sumE bs) :: bs) r ≠ Q.eval r)
        εmsg (MldsaGkr.Verifier.rawError d) 0)
    (k : Nat) (xs : List E) (c : E) (dim : xs.length+k = v) :
    Spec (sumcheck c (extra+3) (List.replicate k none))
      (fun _ => carry ∨ c ≠ remaining A xs k)
      (fun (rs,y) _ => rs.length = k ∧
        (carry ∨ y ≠ MvPolynomial.eval (fun j : Fin v => (xs++rs).getD j 0) A)) εmsg 0 0 := by
  induction k generalizing xs c with
  | zero =>
    apply (Spec.ret ([],c)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    intro _ hp
    simpa [remaining_zero] using hp
  | succ k ih =>
    let i : Fin v := ⟨xs.length, by lia⟩
    let pre := fun j : Fin i.val => xs.getD j.val 0
    let P := carry ∨ c ≠ remaining A xs (k+1)
    let body (a : E) (bs : List E) := do
      let r ← sampleChallenge
      let (rs,y) ← sumcheck (polyEval (a :: (c+sumE bs) :: bs) r) (extra+3) (List.replicate k none)
      return (r::rs,y)
    have step : sumcheck c (extra+3) (List.replicate (k+1) none) =
        (do let a ← readScalar; let bs ← readScalars (extra+1); body a bs) := by
      simp [body, List.replicate_succ, sumcheck, sumcheckRoundPoly, hg, grindProofOfWork,
        VerifierProgram.bind_assoc, VerifierProgram.pure_eq, VerifierProgram.ret_bind]
    rw [step]
    apply (Spec.readE (Post := fun _ _ => P) (fun _ _ h => h) (T := 0) zero_le).bind'
    intro a
    apply (readNSuccSpec (fun _ => P) (fun _ _ h => h) hd extra).bind'
    intro bs
    by_cases hb : bs.length = extra+1
    · have len : v-(i.val+1) = k := by dsimp [i]; lia
      have q (r : E) : (RowConstraints.honestRound A i pre).eval r = remaining A (xs++[r]) k := by
        simpa only [len] using remaining_round A xs i rfl r
      apply ((round i pre c a bs hb).mono (fun _ h => by
        simpa only [q, ←remaining_succ] using h.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      intro r
      apply ((ih (xs++[r]) (polyEval (a :: (c+sumE bs) :: bs) r) (by simp; lia)).mono
        (fun _ h => by simpa only [q] using h) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      rintro ⟨rs,y⟩
      apply (Spec.ret (r::rs,y)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
      rintro _ ⟨hl,hf⟩
      exact ⟨by simpa using hl, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hf⟩
    · exact Spec.dead.mono (fun _ h => hb h.1) (fun _ _ h => h) le_rfl zero_le le_rfl

private theorem price_le {d : Nat} (h : d ≤ 8) : MldsaGkr.Verifier.rawError d ≤ εmsg := by
  simpa [MldsaGkr.Verifier.rawError] using LeanVM.Protocol.EndToEnd.Sound.discount_le 0 d h

def rowRoundsSpec {p : Nat} (carry : Prop) (pr : RowConstraints.Prior E p)
    (g : MldsaGkr.Bridge.Records.Stack (2^p)) (τ : Fin (RowConstraints.dim p) → E) (α c : E) :
    let A := RowConstraints.row_table_poly pr g τ α
    Spec (sumcheck c 5 (List.replicate (RowConstraints.dim p) none))
      (fun _ => carry ∨ c ≠ ∑ b, MvPolynomial.eval (vertex b) A)
      (fun (rs,y) _ => rs.length = RowConstraints.dim p ∧
        (carry ∨ y ≠ MvPolynomial.eval (fun j : Fin (RowConstraints.dim p) => rs.getD j 0) A)) εmsg 0 0 := by
  dsimp only
  apply (plainRounds _ carry 2 (by decide) 4 (price_le (by decide)) ?_ _ [] c (by simp)).mono
    (fun _ h => by simpa only [remaining_start] using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro i pre v a bs hb
  rcases bs with _ | ⟨b,bs⟩ <;> simp at hb
  rcases bs with _ | ⟨d,bs⟩ <;> simp at hb
  rcases bs with _ | ⟨e,bs⟩ <;> simp at hb
  subst bs
  exact rowRoundSpec carry pr g τ α i pre v a b d e

def linearRoundsSpec {p : Nat} (carry : Prop) (g : MldsaGkr.Bridge.Records.Stack (2^p))
    (Ω : Bits (LinearConsistency.roundCount p) → E) (c : E) :
    let A := LinearConsistency.productPoly g Ω
    Spec (sumcheck c 3 (List.replicate (LinearConsistency.roundCount p) none))
      (fun _ => carry ∨ c ≠ ∑ b, MvPolynomial.eval (vertex b) A)
      (fun (rs,y) _ => rs.length = LinearConsistency.roundCount p ∧
        (carry ∨ y ≠ MvPolynomial.eval (fun j : Fin (LinearConsistency.roundCount p) => rs.getD j 0) A)) εmsg 0 0 := by
  dsimp only
  apply (plainRounds _ carry 0 (by decide) 2 (price_le (by decide)) ?_ _ [] c (by simp)).mono
    (fun _ h => by simpa only [remaining_start] using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro i pre v a bs hb
  rcases bs with _ | ⟨b,bs⟩ <;> simp at hb
  subst bs
  exact linearRoundSpec carry g Ω i pre v a b

end
end MldsaGkr.Proof.Protocol

