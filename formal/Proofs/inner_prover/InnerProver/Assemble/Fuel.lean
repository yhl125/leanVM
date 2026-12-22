import InnerProver.Assemble.Marked

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

private theorem bind_id {α β : Type} (x : Id α) (k : α → Id β) : (x >>= k) = k x := rfl

-- Increasing the end of the scan does not move its first success.
private theorem search_more (F : KeccakState → KeccakState) (bits : Nat) (sp : Sponge)
    (n f g : Nat) (le : f ≤ g) (x : E)
    (h : searchM (m := Id) F bits sp n f = some x) :
    searchM (m := Id) F bits sp n g = some x := by
  induction f generalizing n g with
  | zero => contradiction
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [searchM, bind_id] at h ⊢
      split at h <;> rename_i test
      · rwa [ite_eq_left test]
      · rw [ite_eq_right test]
        exact ih _ _ (Nat.le_of_succ_le_succ le) h

private theorem map_more {α : Type} {a b : Option α} {v : α} {edit : α → α}
    (ih : ∀ x, a = some x → b = some x) (h : a.map edit = some v) :
    b.map edit = some v := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ih x hx]
  rfl

theorem marked_more (H : Wire → Digest256) (F : KeccakState → KeccakState)
    (f g : Nat) (le : f ≤ g) (P : VerifierProgram Bool) (S : Option (Script Bool))
    (sp : Sponge) (cs : List (Tree × Nat)) (v : Bool × Wire)
    (h : markedFrom (m := Id) H F f P S sp cs = some v) :
    markedFrom (m := Id) H F g P S sp cs = some v := by
  induction P generalizing S sp cs v with
  | ret | fail => exact h
  | read k ih =>
    exact map_more (ih _ _ _ _) h
  | sample k ih => exact ih _ _ _ _ _ h
  | commit _ _ _ _ ih =>
    exact map_more (ih _ _ _) h
  | query i ps k ih =>
    rw [markedFrom] at h ⊢
    cases e : cs[i]? with
    | none => rwa [e] at h
    | some w =>
      obtain ⟨tree,row⟩ := w
      rw [e] at h
      exact map_more (ih _ _ _ _) h
  | grind bits k ih =>
    simp only [markedFrom,findNonceM,bind_id] at h ⊢
    cases e : searchM (m := Id) F bits sp 0 f with
    | none => rw [e] at h; contradiction
    | some x =>
      rw [e] at h
      rw [search_more F bits sp 0 f g le x e]
      exact map_more (ih _ _ _) h

end MldsaGkr.Prover
