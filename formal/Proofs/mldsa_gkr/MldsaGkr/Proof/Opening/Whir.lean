import MldsaGkr.Proof.Opening.Entry

namespace MldsaGkr.Proof.Opening

variable {α : Type}

open MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound

open Classical in
/-- Fix the entry so the postcondition can use the actual local run. -/
noncomputable def atStart {P : VerifierProgram α} {Pre Post ε L T} (base : List Ev)
    (S : Spec P Pre Post ε L T) {Q : α → List Ev → Prop}
    (transport : ∀ {l a}, P.Reach base l → P.after l = some (.ret a) →
      Post a (base ++ l) → Q a (base ++ l)) :
    Spec P (fun h => h = base ∧ Pre h) Q ε L T where
  D h l := S.D h l ∧ h = base
  V h l := if h = base then S.V h l else 1
  le_one h l := by split_ifs <;> first | exact S.le_one h l | rfl
  start_D h hp := ⟨S.start_D h hp.2, hp.1⟩
  start_V h hp := by simpa only [ite_eq_left hp.1] using S.start_V h hp.2
  read x hl ha hd := ⟨S.read x hl ha hd.1, hd.2⟩
  grind hl ha hd := ⟨S.grind hl ha hd.1, hd.2⟩
  commit w hl ha hw hd := ⟨S.commit w hl ha hw hd.1, hd.2⟩
  sample {h l k} hl ha := by
    by_cases he : h = base
    · simpa only [ite_eq_left he] using S.sample hl ha
    · simp only [ite_eq_right he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)]
  query {h l i ps k rows} hl ha hans := by
    by_cases he : h = base
    · simpa only [ite_eq_left he] using S.query hl ha hans
    · simp [he]
  moveEnd {h l q} hl ha hm hd := by
    by_cases he : h = base
    · simpa only [ite_eq_left he] using S.moveEnd hl ha hm (fun hS => hd ⟨hS, he⟩)
    · simp [he]
  retEnd {h l a} hl ha hd := by
    by_cases he : h = base
    · simpa only [ite_eq_left he] using S.retEnd hl ha (fun hS => hd ⟨hS, he⟩)
    · simp [he]
  retDoom hl ha hd := by simpa only [ite_eq_left hd.2] using S.retDoom hl ha hd.1
  post hl ha hd := by obtain ⟨hs, rfl⟩ := hd; exact transport hl ha (S.post hl ha hs)
  bound hl hn hm hd := by simpa only [ite_eq_left hd.2] using S.bound hl hn hm hd.1

end MldsaGkr.Proof.Opening
