import MldsaGkr.Proof.Opening.Claims

namespace MldsaGkr.Proof.Opening

open MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

private theorem samples_prefix {α : Type} (n : Nat) (k : List E → VerifierProgram α)
    {l : List Ev} {q : VerifierProgram α} (ha : ((sampleChallenges n).bind k).after l = some q)
    (hn : ∀ f, q ≠ .sample f) :
    ∃ z t, z.length = n ∧ l = z.map Ev.sample ++ t ∧ (k z).after t = some q := by
  induction n generalizing k l with
  | zero => exact ⟨[], l, rfl, rfl, ha⟩
  | succ n ih =>
    have he : (sampleChallenges (n+1)).bind k =
        .sample (fun x => (sampleChallenges n).bind fun xs => k (x::xs)) := by
      simp [sampleChallenges, sampleChallenge, VerifierProgram.bind_eq, bind_assoc,
        VerifierProgram.pure_eq, VerifierProgram.bind]
    rw [he] at ha
    cases l with
    | nil => exact False.elim (hn _ (Option.some.inj ha).symm)
    | cons e l =>
      cases e <;> simp only [after, reduceCtorEq] at ha
      rename_i x
      obtain ⟨xs, t, hx, rfl, ht⟩ := ih (fun xs => k (x::xs)) ha
      exact ⟨x::xs, t, by simp [hx], rfl, ht⟩

def drawLog (z : List E) : List Ev := .grind 15 :: z.map Ev.sample

private theorem outOfDomain_prefix {p l q} (ha : (oodFrag p).after l = some q)
    (hs : ∀ f, q ≠ .sample f) (hg : ∀ b k, q ≠ .grind b k) :
    ∃ z t, z.length = 16+p ∧ l = drawLog z ++ t ∧
      (read (fun y => ret (oodClaim z y))).after t = some q := by
  change (grind 15 ((sampleChallenges (16+p)).bind fun z => read (fun y => ret (oodClaim z y)))).after l =
    some q at ha
  cases l with
  | nil => exact False.elim (hg _ _ (Option.some.inj ha).symm)
  | cons e l =>
    cases e <;> simp only [after, reduceCtorEq] at ha
    split at ha <;> try contradiction
    subst_vars
    obtain ⟨z, t, hz, rfl, ht⟩ := samples_prefix _ _ ha hs
    exact ⟨z, t, hz, rfl, ht⟩

theorem at_return {p l c} (ha : (oodFrag p).after l = some (.ret c)) :
    ∃ z y, z.length = 16+p ∧ l = drawLog z ++ [.read y] ∧ c = oodClaim z y := by
  obtain ⟨z, t, hz, rfl, ht⟩ := outOfDomain_prefix ha (by simp) (by simp)
  cases t with
  | nil => simp [after] at ht
  | cons e t =>
    cases e <;> simp only [after, reduceCtorEq] at ht
    obtain ⟨rfl, rfl⟩ := after_ret_eq ht
    exact ⟨_, _, hz, rfl, rfl⟩

private def coords (z : List E) : Fin z.length → E := fun i => z[i]

private theorem list_coords (z : List E) : List.ofFn (coords z) = z := List.ofFn_getElem

theorem read_coords (μ : Nat) (h : List Ev) (z : List E) (t : List Ev)
    (hn : μ = z.length) (hs : pointStart μ (h ++ z.map Ev.sample ++ t) = h.length) :
    ∃ f, oodPoint μ (h ++ z.map Ev.sample ++ t) = some f ∧ List.ofFn f = z := by
  subst μ
  refine ⟨coords z, ?_, list_coords z⟩
  have hm : (z.map Ev.sample).mapM (fun e => match e with
      | Ev.sample x => some x | _ => none) = some z := by
    clear hs
    induction z with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl
  unfold oodPoint
  rw [hs, List.append_assoc, List.take_length_add_append, List.drop_left,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  change (do
    let xs ← (z.map Ev.sample).mapM (fun e => match e with | .sample x => some x | _ => none)
    guard (xs.length = z.length)
    return fun (i : Fin z.length) => xs.getD i 0) = some (coords z)
  simp [hm]
  rfl

theorem inner_outOfDomain_row {p : Nat} (hp : p = 8 ∨ p = 9 ∨ p = 10) :
    Nat.choose 127 2 * (16+p) ≤ 2 ^ (LeanVM.Parameters.Whir.oodGrindingBits + 3) := by
  rw [Nat.choose_two_right]
  rcases hp with rfl | rfl | rfl <;> decide

end MldsaGkr.Proof.Opening
