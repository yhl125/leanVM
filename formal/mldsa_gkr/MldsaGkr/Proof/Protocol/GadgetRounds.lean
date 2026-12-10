import MldsaGkr.Proof.Protocol.GadgetMoves

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction TerminalDraw GadgetLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section

private def oneRound (count : Nat) (mode : Option E) (c : E) : VerifierProgram (E × E) := do
  let coeff ← sumcheckRoundPoly count c mode
  let x ← sampleChallenge
  return (x,polyEval coeff x)

private theorem sumcheck_step (count : Nat) (mode : Option E) (rs : List (Option E)) (c : E) :
    sumcheck c count (mode::rs) = (do
      let (x,v) ← oneRound count mode c
      let (xs,y) ← sumcheck v count rs
      return (x::xs,y)) := by
  simp [oneRound,sumcheck,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]

private def phase {V : Type} (bind : E → V → V → V) (K : V → E)
    (weight : E → Bool → E) (mode : E → Option E) (count : Nat) (carry : Prop)
    (step : ∀ {n} (r : Fin (n+1) → E) (v : Bits (n+1) → V) (c : E),
      Spec (oneRound count (mode (r 0)) c)
        (fun _ => carry ∨ c ≠ weighted (fun i => weight (r i)) (K ∘ v))
        (fun (x,y) _ => carry ∨ y ≠ weighted (fun i => weight (r i.succ))
          (K ∘ bindTable bind x v)) εmsg 0 0)
    {n : Nat} (r : Fin n → E) (v : Bits n → V) (c : E) :
    Spec (sumcheck c count ((List.ofFn r).map mode))
      (fun _ => carry ∨ c ≠ weighted (fun i => weight (r i)) (K ∘ v))
      (fun (xs,y) _ => xs.length = n ∧ (carry ∨
        y ≠ K (folded bind (fun i => xs.getD i.val 0) v))) εmsg 0 0 := by
  induction n generalizing c with
  | zero =>
    simp only [List.ofFn_zero, List.map_nil, sumcheck]
    apply (Spec.ret ([],c)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    intro _ h
    refine ⟨rfl,h.imp_right ?_⟩
    simp [weighted,folded]
    intro ne eq
    exact ne (eq.trans (congrArg (fun b => K (v b)) (Subsingleton.elim _ _)))
  | succ n ih =>
    rw [List.ofFn_succ, List.map_cons, sumcheck_step]
    apply (step r v c).bind'
    rintro ⟨x,y⟩
    apply (ih (Fin.tail r) (bindTable bind x v) y).bind'
    rintro ⟨xs,z⟩
    apply (Spec.ret (x::xs,z)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    rintro _ ⟨len,h⟩
    exact ⟨by simp [len],h⟩

private theorem small3 : Verifier.rawError 3 ≤ εmsg := by
  simpa [Verifier.rawError] using LeanVM.Protocol.EndToEnd.Sound.discount_le 0 3 (by decide)

private def pairWeight (x : E) (b : Bool) := if b then x else 1-x

def gadgetPackRoundsSpec {I : Type} [Fintype I] (w : I → E) {n : Nat} (r : Fin n → E)
    (v : Bits n → I → PairRow E) (c : E) (carry : Prop) :
    Spec (sumcheck c 3 ((List.ofFn r).map some))
      (fun _ => carry ∨ c ≠ weighted (fun i => pairWeight (r i)) (products w ∘ v))
      (fun (xs,y) _ => xs.length = n ∧ (carry ∨ y ≠ products w
        (folded bindPairs (fun i => xs.getD i.val 0) v))) εmsg 0 0 := by
  apply phase
  intro k r v c
  let w' := fun z : Bits k × I => (∏ i, pairWeight (r i.succ) (z.1 i)) * w z.2
  let l := fun z : Bits k × I => v (Fin.cons false z.1) z.2
  let h := fun z : Bits k × I => v (Fin.cons true z.1) z.2
  let q := pairPoly w' l h
  have ev (x : E) : q.eval x = weighted (fun i => pairWeight (r i.succ))
      (products w ∘ bindTable bindPairs x v) := by
    simp only [q,pair_eval,weighted,products,Function.comp_apply,bindTable,bindPairs,
      Fintype.sum_prod_type,w',l,h,mul_sum,mul_assoc]
  have en (b : Bool) : q.eval (if b then 1 else 0) = weighted (fun i => pairWeight (r i.succ))
      (fun z => products w (v (Fin.cons b z))) := by
    cases b <;> simp [ev, weighted, Function.comp_apply, products, bindTable, bindPairs, PairRow.bind, ProductTreeStep.blend]
  have start : weighted (fun i => pairWeight (r i)) (products w ∘ v) =
      ProductTreeStep.blend (r 0) (q.eval 0) (q.eval 1) := by
    rw [weighted_cons]
    simp only [Fin.tail_def, Function.comp_apply, pairWeight]
    exact congrArg₂ (fun a b => (1-r 0)*a + r 0*b) (en false).symm (en true).symm
  let body (a b : E) := do
    let x ← sampleChallenge
    return (x,polyEval [c+r 0*(a+b),a,b] x)
  have rep : oneRound 3 (some (r 0)) c = (do let a ← readScalar; let b ← readScalar; body a b) := by
    simp [oneRound,body,sumcheckRoundPoly,readScalars,grindProofOfWork,show grindingBits 3 = 0 by decide,
      sumE,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
  rw [rep]
  let P := carry ∨ c ≠ ProductTreeStep.blend (r 0) (q.eval 0) (q.eval 1)
  apply (Spec.readE (Post := fun _ _ => P) (fun _ _ hh => by simpa only [start] using hh)
    (T := 0) zero_le).bind'
  intro a
  apply (Spec.readE (Post := fun _ _ => P) (fun _ _ hh => hh) small3).bind'
  intro b
  apply (gadgetPackSpec carry w' l h c (r 0) a b).bind'
  intro x
  apply (Spec.ret _).mono _ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  intro _ hh
  exact hh.imp_right (fun ne eq => ne (eq.trans (ev x).symm))

/-- The cubic position rounds bind the three operands and their position weight at the same point. -/
def gadgetPositionRoundsSpec {n : Nat} (κ : E) (v : Bits n → PositionRow E) (c : E) (carry : Prop) :
    Spec (sumcheck c 4 (List.replicate n none))
      (fun _ => carry ∨ c ≠ ∑ b, gateValue κ (v b))
      (fun (xs,y) _ => xs.length = n ∧ (carry ∨ y ≠ gateValue κ
        (folded PositionRow.bind (fun i => xs.getD i.val 0) v))) εmsg 0 0 := by
  let one := fun (_ : E) (_ : Bool) => (1 : E)
  have init (r : Fin n → E) : weighted (fun i => one (r i)) (gateValue κ ∘ v) =
      ∑ b, gateValue κ (v b) := by simp [weighted,one]
  have modes : ((List.ofFn fun _ : Fin n => (0:E)).map (fun _ => (none : Option E))) =
      List.replicate n none := by simp
  rw [←modes]
  apply (phase PositionRow.bind (gateValue κ) one (fun _ => none) 4 carry ?_
    (fun _ => (0 : E)) v c).mono
    (fun _ h => by simpa only [init] using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro k r v c
  let l := fun z : Bits k => v (Fin.cons false z)
  let h := fun z : Bits k => v (Fin.cons true z)
  let q := posPoly κ l h
  have ev (x : E) : q.eval x = weighted (fun i => one (r i.succ))
      (gateValue κ ∘ bindTable PositionRow.bind x v) := by
    simp [q,pos_eval,weighted,one,gateValue,bindTable,l,h]
  have start : weighted (fun i => one (r i)) (gateValue κ ∘ v) = q.eval 0 + q.eval 1 := by
    rw [weighted_cons,ev,ev]
    simp [one,weighted,Fin.tail_def,Function.comp_apply,gateValue,bindTable,PositionRow.bind,ProductTreeStep.blend]
  let body (a b d : E) := do
    let x ← sampleChallenge
    return (x,polyEval [a,c+sumE [b,d],b,d] x)
  have rep : oneRound 4 none c = (do
      let a ← readScalar; let b ← readScalar; let d ← readScalar; body a b d) := by
    simp [oneRound,body,sumcheckRoundPoly,readScalars,grindProofOfWork,show grindingBits 3 = 0 by decide,
      VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
  rw [rep]
  let P := carry ∨ c ≠ q.eval 0 + q.eval 1
  apply (Spec.readE (Post := fun _ _ => P) (fun _ _ hh => by simpa only [start] using hh)
    (T := 0) zero_le).bind'
  intro a
  apply (Spec.readE (Post := fun _ _ => P) (fun _ _ hh => hh) (T := 0) zero_le).bind'
  intro b
  apply (Spec.readE (Post := fun _ _ => P) (fun _ _ hh => hh) small3).bind'
  intro d
  apply (gadgetPositionSpec carry κ l h c a b d).bind'
  intro x
  apply (Spec.ret _).mono _ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  intro _ hh
  exact hh.imp_right (fun ne eq => ne (eq.trans (ev x).symm))

end
end MldsaGkr.Proof.Protocol

