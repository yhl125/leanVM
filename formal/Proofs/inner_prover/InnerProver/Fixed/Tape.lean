import InnerProver.Fixed.Phase

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

variable {α β : Type}

/-- Interpret a scalar fragment at an absolute sample offset. The only
operation advancing the offset is the script's actual sample constructor. -/
def replay (raw : Nat → E) : Script α → Nat → Option (Nat × α)
  | .ret a, i => some (i, a)
  | .send _ next, i => replay raw next i
  | .sample next, i => replay raw (next (raw i)) (i+1)
  | _, _ => none

theorem replay_bind (raw : Nat → E) (s : Script α) (f : α → Script β) (i : Nat) :
    replay raw (s.bind f) i =
      (replay raw s i).bind fun (j, x) => replay raw (f x) j := by
  induction s generalizing i <;> simp only [Script.bind, replay, Option.bind_some, Option.bind_none, *]

theorem replay_send (raw : Nat → E) (xs : List E) (i : Nat) :
    replay raw (Script.sendList xs) i = some (i, ()) := by
  induction xs <;> simp only [Script.sendList, replay, *]

theorem replay_samples (raw : Nat → E) (n i : Nat) :
    replay raw (Script.sampleN n) i = some (i+n, (List.range' i n).map raw) := by
  induction n generalizing i with
  | zero => simp [Script.sampleN, replay]
  | succ n ih =>
    simp only [Script.sampleN, Script.sampleE, Script.bind_eq, Script.pure_eq,
      replay_bind, replay, Option.bind_some, ih, List.range'_succ, List.map_cons]
    rw [show i+1+n = i+(n+1) by omega]

/-- The samples of any phase are consecutive, even if its messages are
functions of earlier draws. -/
theorem phase_origin {V : Type} {n : Nat} (raw : Nat → E) (i : Nat)
    (bind : E → V → V → V) (save : V → Cache V)
    (send : ∀ {m : Nat}, (Fin m → E) → (Bits (m+1) → V) → List E)
    (r : Fin n → E) (v : Bits n → V) :
    ∃ row, replay raw (phase bind save send r v) i =
      some (i+n, (List.range' i n).map raw, row) := by
  induction n generalizing i with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    rw [phase]
    simp only [Script.bind_eq, Script.pure_eq, replay_bind, replay_send, Option.bind_some,
      Script.sampleE, replay, List.range'_succ, List.map_cons]
    generalize (cacheCube save (bindTable bind (raw i) v)).read = w
    obtain ⟨row, hr⟩ := ih (i+1) (Fin.tail r) w
    exact ⟨row, by rw [hr]; simp only [Option.bind_some, show i+1+n = i+(n+1) by omega]⟩

def draws : List Ev → List E
  | [] => []
  | .sample x :: rest => x :: draws rest
  | _ :: rest => draws rest

/-- Agreement is required only at the actual sample events, in order. -/
def AtOffset (raw : Nat → E) (i : Nat) (events : List Ev) : Prop :=
  ∀ j x, (draws events)[j]? = some x → raw (i+j) = x

theorem replay_walk (raw : Nat → E) (s : Script α) (i stop : Nat) (a b : α)
    (events : List Ev) (he : AtOffset raw i events)
    (hs : replay raw s i = some (stop, a)) (hw : s.walk events = some (.ret b)) :
    a = b ∧ stop = i + (draws events).length := by
  induction s generalizing events i with
  | ret x =>
    cases events with
    | nil => simp [replay] at hs; simp [Script.walk] at hw; simp [draws, ← hs.1, ← hs.2, hw]
    | cons e es => cases e <;> simp [Script.walk, Script.step] at hw
  | send x next ih =>
    cases events with
    | nil => simp [Script.walk] at hw
    | cons e es =>
      cases e <;> simp [Script.walk, Script.step] at hw
      exact ih i es he hs hw
  | sample next ih =>
    cases events with
    | nil => simp [Script.walk] at hw
    | cons e es =>
      cases e <;> simp [Script.walk, Script.step] at hw
      rename_i x
      have head : raw i = x := he 0 x rfl
      have tail : AtOffset raw (i+1) es := by
        intro j y hy
        rw [show i+1+j = i+(j+1) by omega]
        exact he (j+1) y hy
      rw [replay, head] at hs
      obtain ⟨eq,len⟩ := ih x (i+1) es tail hs hw
      exact ⟨eq, by rw [draws, List.length_cons, len]; omega⟩
  | grind | commit | query => simp [replay] at hs

end MldsaGkr.Prover.Fixed
