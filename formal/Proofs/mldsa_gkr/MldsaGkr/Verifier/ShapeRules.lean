import MldsaGkr.Verifier.FrontFacts
namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

inductive Op | read | draw | work (bits : Nat) | commit (height width : Nat) | query
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def EvOp : Ev → Op
  | .read _ => .read | .sample _ => .draw | .grind b => .work b
  | .commit h w _ => .commit h w | .query _ => .query

/-- Every successful continuation consumes the indicated operations. Rejection can stop a prefix. -/
inductive Fits {α : Type} (Q : α → Prop) : List Op → VerifierProgram α → Prop
  | ret {a} (ha : Q a) : Fits Q [] (.ret a)
  | fail {s} : Fits Q s .fail
  | read {s k} (hk : ∀ x, Fits Q s (k x)) : Fits Q (.read :: s) (.read k)
  | draw {s k} (hk : ∀ x, Fits Q s (k x)) : Fits Q (.draw :: s) (.sample k)
  | work {s k b} (hk : Fits Q s k) : Fits Q (.work b :: s) (.grind b k)
  | commit {s k h w r} (hk : Fits Q s k) : Fits Q (.commit h w :: s) (.commit h w r k)
  | query {s k i ps} (hk : ∀ rows, Fits Q s (k rows)) : Fits Q (.query :: s) (.query i ps k)

namespace Fits

variable {α β : Type} {Q : α → Prop} {R : β → Prop} {s t : List Op}
theorem seq {P : VerifierProgram α} {k : α → VerifierProgram β} (h : Fits Q s P)
    (hk : ∀ a, Q a → Fits R t (k a)) : Fits R (s++t) (P >>= k) := by
  induction h with
  | ret ha => exact hk _ ha
  | fail => exact .fail
  | read _ ih => exact .read ih
  | draw _ ih => exact .draw ih
  | work _ ih => exact .work ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

theorem lastSeq {P : VerifierProgram α} {k : α → VerifierProgram β} (h : Fits Q s P)
    (hk : ∀ a, Q a → Fits R [] (k a)) : Fits R s (P >>= k) := by
  simpa only [List.append_nil] using h.seq hk

theorem pure (a : α) (ha : Q a) : Fits Q [] (Pure.pure a : VerifierProgram α) := Fits.ret ha

theorem weakening {R : α → Prop} {P : VerifierProgram α} (h : Fits Q s P) (hr : ∀ a, Q a → R a) :
    Fits R s P := by
  simpa only [List.append_nil,VerifierProgram.bind_eq,VerifierProgram.bind_ret] using
    h.seq (k := VerifierProgram.ret) (t := []) (fun a ha => Fits.ret (hr a ha))

theorem reads (n : Nat) : Fits (fun xs => xs.length = n) (List.replicate n .read) (readScalars n) := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih =>
    exact .read (fun a => by
      simpa only [List.append_nil,VerifierProgram.ret_bind,VerifierProgram.bind_eq,VerifierProgram.pure_eq] using ih.seq (t := []) (fun xs hx => Fits.ret (by simpa using hx)))

theorem draws (n : Nat) : Fits (fun xs => xs.length = n) (List.replicate n .draw) (sampleChallenges n) := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih =>
    exact .draw (fun a => by
      simpa only [List.append_nil,VerifierProgram.ret_bind,VerifierProgram.bind_eq,VerifierProgram.pure_eq] using ih.seq (t := []) (fun xs hx => Fits.ret (by simpa using hx)))

theorem check (q : Prop) [Decidable q] : Fits (fun _ => q) [] (require q) := by
  unfold require
  split
  · exact .ret ‹_›
  · exact .fail

theorem scalar : Fits (fun _ => True) [.read] readScalar := .read (fun _ => .ret trivial)
theorem sample : Fits (fun _ => True) [.draw] sampleChallenge := .draw (fun _ => .ret trivial)
def workOps (b : Nat) : List Op := if b = 0 then [] else [.work b]

theorem grind (b : Nat) : Fits (fun _ => True) (workOps b) (grindProofOfWork b) := by
  unfold grindProofOfWork workOps
  split
  · exact .ret trivial
  · exact .work (.ret trivial)

theorem history {P : VerifierProgram α} (hf : Fits Q s P) {h : List Ev} {q : VerifierProgram α}
    (ha : P.after h = some q) : ∃ t, h.map EvOp ++ t = s ∧ Fits Q t q := by
  induction h generalizing P q s with
  | nil =>
    simp only [VerifierProgram.after,Option.some.injEq] at ha
    exact ⟨s,rfl,ha ▸ hf⟩
  | cons e h ih =>
    cases hf <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    all_goals try split at ha <;> simp_all only [reduceCtorEq]
    all_goals first | obtain ⟨rfl,rfl⟩ := ‹_ ∧ _› | subst_vars
    all_goals
      obtain ⟨t,ht,hs⟩ := ih (by solve_by_elim) ha
      exact ⟨t,congrArg (List.cons _) ht,hs⟩

end Fits
end MldsaGkr.Verifier
