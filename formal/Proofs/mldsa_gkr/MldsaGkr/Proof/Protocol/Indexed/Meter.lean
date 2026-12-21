import MldsaGkr.Proof.Protocol.Meter
import MldsaGkr.Proof.Protocol.Indexed.Assemble
import MldsaGkr.Proof.Opening.Sets.LevelPrices

namespace MldsaGkr.Proof.Protocol.Indexed

-- The local event offset and the verifier history do not depend on the layout.
alias Meter := MldsaGkr.Proof.Protocol.Meter
alias Meter.Bill := MldsaGkr.Proof.Protocol.Meter.Bill
alias Meter.Rate := MldsaGkr.Proof.Protocol.Meter.Rate

open MldsaGkr.Verifier (Op EvOp Fits rawError)
open LeanVM.Protocol.Compile
open scoped ENNReal

/-- Compare every prover event. Draw entries are never queried by Meter.
    The final zero in the profile belongs to the opening batch draw. -/
def covered : List Op → List Nat → List Nat → Bool
  | [], [], [0] => true
  | o::os, a::xs, b::ys => (o.boundary.isNone || decide (a ≤ b)) && covered os xs ys
  | _, _, _ => false

private theorem covered_move {l : List Ev} (hm : EndsMove l) {os xs ys}
    (h : covered (l.map EvOp ++ os) xs ys = true) : xs.getD (l.length-1) 0 ≤ ys.getD (l.length-1) 0 := by
  induction l generalizing xs ys with
  | nil => contradiction
  | cons e l ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [List.map_cons,List.cons_append,covered,Bool.and_eq_true] at h
        cases l with
        | nil =>
          change x ≤ y
          have he : (EvOp e).boundary.isNone = false := by cases e <;> first | rfl | contradiction
          rw [he,Bool.false_or] at h
          exact of_decide_eq_true h.1
        | cons a l =>
          have ht : EndsMove (a::l) := by
            delta EndsMove at hm ⊢
            rw [List.getLast?_cons_cons] at hm
            exact hm
          exact ih ht h.2

theorem profileBill {α : Type} {P : VerifierProgram α} {Pre Post ε L T} {S : Spec P Pre Post ε L T}
    {R ops xs ys} (fit : Fits R ops P) (ok : covered ops xs ys = true) (bill : Meter.Bill S xs) :
    Meter.Bill S ys := by
  constructor
  intro base l hr ne hm hd
  obtain ⟨q,hq⟩ := hr.after_isSome
  obtain ⟨tail,eq,_⟩ := fit.history hq
  rw [←eq] at ok
  apply (bill.bound hr ne hm hd).trans
  delta rawError
  gcongr
  exact covered_move hm ok

end MldsaGkr.Proof.Protocol.Indexed
