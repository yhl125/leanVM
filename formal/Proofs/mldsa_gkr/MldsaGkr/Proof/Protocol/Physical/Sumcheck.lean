import MldsaGkr.Proof.Protocol.Sumcheck
import MldsaGkr.Proof.Protocol.Physical.PlainRounds

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Reduction TerminalDraw Sumcheck
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section

private def plainRounds {v : Nat} (A : MvPolynomial (Fin v) E) (carry : Prop) (extra : Nat)
    (_hg : grindingBits (extra+2) = 0) (d : Nat) (hd : MldsaGkr.Verifier.rawError d ≤ εmsg)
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
      simp [body, List.replicate_succ, sumcheck, sumcheckRoundPoly,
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
  simpa [MldsaGkr.Verifier.rawError] using LeanVM.Protocol.EndToEnd.Sound.discount_le 0 d (h.trans (by decide))

def rowRoundsSpec (v : Profiles.Variant) {p : Nat} (carry : Prop) (pr : Row.Prior v E p)
    (g : MldsaGkr.Bridge.Sets.Stack (2^p)) (τ : Fin (Row.dim v p) → E) (α c : E) :
    let A := Row.row_table_poly v pr g τ α
    Spec (sumcheck c 5 (List.replicate (Row.dim v p) none))
      (fun _ => carry ∨ c ≠ ∑ b, MvPolynomial.eval (vertex b) A)
      (fun (rs,y) _ => rs.length = Row.dim v p ∧
        (carry ∨ y ≠ MvPolynomial.eval (fun j : Fin (Row.dim v p) => rs.getD j 0) A)) εmsg 0 0 := by
  dsimp only
  apply (plainRounds _ carry 2 (by decide) 4 (price_le (by decide)) ?_ _ [] c (by simp)).mono
    (fun _ h => by simpa only [remaining_start] using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro i pre val a bs hb
  rcases bs with _ | ⟨b,bs⟩ <;> simp at hb
  rcases bs with _ | ⟨d,bs⟩ <;> simp at hb
  rcases bs with _ | ⟨e,bs⟩ <;> simp at hb
  subst bs
  exact rowRoundSpec v carry pr g τ α i pre val a b d e

def linearRoundsSpec {p : Nat} (carry : Prop) (g : MldsaGkr.Bridge.Sets.Stack (2^p))
    (Ω : Bits (Linear.roundCount p) → E) (c : E) :
    let A := Linear.productPoly g Ω
    Spec (sumcheck c 3 (List.replicate (Linear.roundCount p) none))
      (fun _ => carry ∨ c ≠ ∑ b, MvPolynomial.eval (vertex b) A)
      (fun (rs,y) _ => rs.length = Linear.roundCount p ∧
        (carry ∨ y ≠ MvPolynomial.eval (fun j : Fin (Linear.roundCount p) => rs.getD j 0) A)) εmsg 0 0 := by
  dsimp only
  apply (plainRounds _ carry 0 (by decide) 2 (price_le (by decide)) ?_ _ [] c (by simp)).mono
    (fun _ h => by simpa only [remaining_start] using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro i pre val a bs hb
  rcases bs with _ | ⟨b,bs⟩ <;> simp at hb
  subst bs
  exact linearRoundSpec carry g Ω i pre val a b

end
end MldsaGkr.Proof.Protocol.Physical
