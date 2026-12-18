import LeanVM.Protocol.Compile.Prog

namespace MldsaGkr.Proof.Interactive

open LeanVM.Parameters LeanVM.Protocol.Compile
open scoped BigOperators ENNReal

/-- A deterministic prover, with an optional abort at any history. -/
structure Strategy where
  readV : List Ev → E
  word : List Ev → ℕ → ℕ → Word
  stop : List Ev → Bool
  shaped : ∀ h ht w, WellShaped w (word h ht w)

private noncomputable def average (f : E → ENNReal) : ENNReal :=
  (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, f c

/-- The probability of acceptance with a history failing the goal. -/
noncomputable def accBad (S : Strategy) (G : List Ev → Prop)
    (h : List Ev) (p : VerifierProgram Bool) : ENNReal := by
  classical
  exact if S.stop h then 0 else
    match p with
    | .ret true => if G h then 0 else 1
    | .ret false | .fail => 0
    | .read k =>
        let x := S.readV h
        accBad S G (h ++ [.read x]) (k x)
    | .grind b k => accBad S G (h ++ [.grind b]) k
    | .commit ht w _ k => accBad S G (h ++ [.commit ht w (S.word h ht w)]) k
    | .sample k => average fun c => accBad S G (h ++ [.sample c]) (k c)
    | .query i ps k =>
        match answer h i ps with
        | none => 0
        | some rows => accBad S G (h ++ [.query rows]) (k rows)
termination_by structural p

/-- A single successful event, allowing every legal prover choice and challenge. -/
inductive Next : List Ev → VerifierProgram Bool → List Ev → VerifierProgram Bool → Prop where
  | read {h k} (x : E) : Next h (.read k) (h ++ [.read x]) (k x)
  | grind {h b k} : Next h (.grind b k) (h ++ [.grind b]) k
  | commit {r h ht w k} (word : Word) : WellShaped w word →
      Next h (.commit ht w r k) (h ++ [.commit ht w word]) k
  | sample {h k} (c : E) : Next h (.sample k) (h ++ [.sample c]) (k c)
  | query {h i ps k rows} : answer h i ps = some rows →
      Next h (.query i ps k) (h ++ [.query rows]) (k rows)

variable {P : VerifierProgram Bool} {G : List Ev → Prop}

/-- The singleton group charge at a boundary with a verifier move, or the empty list. -/
noncomputable def groupCosts (C : CertG P G) (h : List Ev) :
    VerifierProgram Bool → List ENNReal
  | .sample _ | .query _ _ _ => by classical exact if Boundary h then [C.ε h] else []
  | _ => []

/-- The ordered charges along a continuation. A run can stop at a verdict, failure, missing
opening, or voluntary abort. -/
inductive RunCosts (C : CertG P G) : List Ev → VerifierProgram Bool → List ENNReal → Prop where
  | halt (h p) : RunCosts C h p (groupCosts C h p)
  | step {h p h' p' es} : Next h p h' p' → RunCosts C h' p' es →
      RunCosts C h p (groupCosts C h p ++ es)

/-- The supremum of the sum of charges over all continuations. -/
noncomputable def budget (C : CertG P G) (h : List Ev) (p : VerifierProgram Bool) : ENNReal :=
  ⨆ es : {es // RunCosts C h p es}, es.val.sum

theorem next_valid {h p h' p'} (step : Next h p h' p')
    (hr : P.Reachable h) (ha : P.after h = some p) :
    P.Reachable h' ∧ P.after h' = some p' := by
  refine ⟨?_, ?_⟩
  · cases step with
    | read x => exact hr.read x ha
    | grind => exact hr.grind ha
    | commit word hw => exact hr.commit word ha hw
    | sample c => exact hr.sample c ha
    | query hs => exact hr.query ha hs
  · cases step <;>
      rw [VerifierProgram.after_append_single _ ha] <;> simp [VerifierProgram.after]

private theorem budget_step (C : CertG P G) {h p h' p'} (step : Next h p h' p') :
    (groupCosts C h p).sum + budget C h' p' ≤ budget C h p := by
  let : Nonempty {es // RunCosts C h' p' es} := ⟨⟨_, .halt h' p'⟩⟩
  rw [budget, ENNReal.add_iSup]
  refine iSup_le fun ⟨es, hes⟩ => ?_
  rw [← List.sum_append]
  exact le_iSup (fun s : {es // RunCosts C h p es} => s.val.sum) ⟨_, .step step hes⟩

private theorem average_mono {f g : E → ENNReal} (h : ∀ c, f c ≤ g c) :
    average f ≤ average g :=
  mul_le_mul_right (Finset.sum_le_sum fun c _ => h c) _

private theorem inv_card_mul : (Fintype.card E : ENNReal)⁻¹ * Fintype.card E = 1 := by
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast (Fintype.card_ne_zero : Fintype.card E ≠ 0)
  · simp

private theorem average_const (a : ENNReal) : average (fun _ => a) = a := by
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_card_mul, one_mul]

private theorem average_add_const (f : E → ENNReal) (a : ENNReal) :
    average (fun c => f c + a) = average f + a := by
  calc
    _ = average f + average (fun _ => a) := by
      simp only [average, Finset.sum_add_distrib, mul_add]
    _ = _ := by rw [average_const]

private theorem accBad_le_one (S : Strategy) (G : List Ev → Prop) :
    ∀ (p : VerifierProgram Bool) h, accBad S G h p ≤ 1 := by
  classical
  intro p
  induction p with
  | ret b => cases b <;> intro h <;> by_cases hg : G h <;> by_cases hs : S.stop h = true <;>
      simp [accBad, hg, hs]
  | fail => intro h; simp [accBad]
  | read k ih =>
      intro h
      by_cases hs : S.stop h = true <;> simp [accBad, hs, ih]
  | grind b k ih =>
      intro h
      by_cases hs : S.stop h = true <;> simp [accBad, hs, ih]
  | commit ht w row k ih =>
      intro h
      by_cases hs : S.stop h = true <;> simp [accBad, hs, ih]
  | sample k ih =>
      intro h
      simp only [accBad]
      split
      · exact zero_le
      · exact (average_mono fun c => ih c _).trans_eq (average_const 1)
  | query i ps k ih =>
      intro h
      by_cases hs : S.stop h = true
      · simp [accBad, hs]
      · cases ha : answer h i ps <;> simp [accBad, hs, ha, ih]

private theorem boundary_append (h : List Ev) (e : Ev) :
    Boundary (h ++ [e]) ↔
      match e with
      | .read _ | .grind _ | .commit _ _ _ => True
      | _ => False := by
  cases h with
  | nil => cases e <;> rfl
  | cons x h =>
      change (match ((x :: h) ++ [e]).getLast? with
        | some (.read _) | some (.grind _) | some (.commit _ _ _) => True
        | _ => False) ↔ _
      rw [List.getLast?_append_cons]
      cases e <;> rfl

private def AtGroup (p : VerifierProgram Bool) : Prop :=
  (∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)

private theorem groupCosts_of_group (C : CertG P G) {h p} (hg : AtGroup p)
    (hb : Boundary h) : groupCosts C h p = [C.ε h] := by
  rcases hg with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [groupCosts, hb]

private theorem finish_group (C : CertG P G) (S : Strategy) {h p a}
    (hr : P.Reachable h) (ha : P.after h = some p) (hg : AtGroup p)
    (hacc : accBad S G h p ≤ esc C.D h p + a)
    (hbudget : (groupCosts C h p).sum + a ≤ budget C h p) :
    (Boundary h → C.D h → accBad S G h p ≤ budget C h p) ∧
      accBad S G h p ≤ esc C.D h p + budget C h p := by
  constructor
  · intro hb hd
    rw [groupCosts_of_group C hg hb, List.sum_singleton] at hbudget
    exact hacc.trans ((add_le_add_left (C.group hr hb ha hg hd) a).trans hbudget)
  · exact hacc.trans (add_le_add_right (le_add_self.trans hbudget) _)

private theorem finish_prover (C : CertG P G) (S : Strategy) {h p h' p'}
    (step : Next h p h' p') (hb' : Boundary h') (keep : C.D h → C.D h')
    (hacc : accBad S G h p ≤ accBad S G h' p')
    (hesc : ¬ C.D h → esc C.D h p = 1)
    (ih : Boundary h' → C.D h' → accBad S G h' p' ≤ budget C h' p') :
    (Boundary h → C.D h → accBad S G h p ≤ budget C h p) ∧
      accBad S G h p ≤ esc C.D h p + budget C h p := by
  classical
  have from_failure (hd : C.D h) : accBad S G h p ≤ budget C h p :=
    hacc.trans ((ih hb' (keep hd)).trans (le_add_self.trans (budget_step C step)))
  refine ⟨fun _ => from_failure, ?_⟩
  by_cases hd : C.D h
  · exact (from_failure hd).trans le_add_self
  · rw [hesc hd]
    exact (accBad_le_one S G p h).trans le_self_add

-- At a group interior, carry esc until a prover move or verdict supplies the induction base.
private theorem accBad_le_aux (C : CertG P G) (S : Strategy) :
    ∀ (p : VerifierProgram Bool) h, P.Reachable h → P.after h = some p →
      (Boundary h → C.D h → accBad S G h p ≤ budget C h p) ∧
        accBad S G h p ≤ esc C.D h p + budget C h p := by
  classical
  intro p
  induction p with
  | ret b =>
      intro h hr ha
      cases b
      · simp [accBad]
      · by_cases hd : C.D h
        · simp [accBad, C.final hr ha hd]
        · refine ⟨fun _ hh => (hd hh).elim, ?_⟩
          simpa [esc, hd] using (accBad_le_one S G (.ret true) h).trans
            (le_self_add : 1 ≤ 1 + budget C h (.ret true))
  | fail => intro h hr ha; simp [accBad]
  | read k ih =>
      intro h hr ha
      let step : Next h (.read k) _ _ := .read (S.readV h)
      have ⟨hr', ha'⟩ := next_valid step hr ha
      apply finish_prover C S step ((boundary_append _ _).2 trivial)
        (C.read (S.readV h) hr ha) ?_ (by intro hd; simp [esc, hd]) (ih _ _ hr' ha').1
      by_cases hs : S.stop h = true <;> simp [accBad, hs]
  | grind b k ih =>
      intro h hr ha
      let step : Next h (.grind b k) _ _ := .grind
      have ⟨hr', ha'⟩ := next_valid step hr ha
      apply finish_prover C S step ((boundary_append _ _).2 trivial)
        (C.grind hr ha) ?_ (by intro hd; simp [esc, hd]) (ih _ hr' ha').1
      by_cases hs : S.stop h = true <;> simp [accBad, hs]
  | commit ht w row k ih =>
      intro h hr ha
      let step : Next h (.commit ht w row k) _ _ := .commit _ (S.shaped h ht w)
      have ⟨hr', ha'⟩ := next_valid step hr ha
      apply finish_prover C S step ((boundary_append _ _).2 trivial)
        (C.commit _ hr ha (S.shaped h ht w)) ?_ (by intro hd; simp [esc, hd]) (ih _ hr' ha').1
      by_cases hs : S.stop h = true <;> simp [accBad, hs]
  | sample k ih =>
      intro h hr ha
      let a := ⨆ c : E, budget C (h ++ [.sample c]) (k c)
      apply finish_group C S hr ha (Or.inl ⟨k, rfl⟩) (a := a)
      · simp only [accBad]
        split
        · exact zero_le
        · change _ ≤ average (fun c => esc C.D (h ++ [.sample c]) (k c)) + a
          rw [← average_add_const]
          apply average_mono
          intro c
          have ⟨hr', ha'⟩ := next_valid (.sample c) hr ha
          have hc : budget C (h ++ [.sample c]) (k c) ≤ a :=
            le_iSup (fun d : E => budget C (h ++ [.sample d]) (k d)) c
          exact (ih c _ hr' ha').2.trans (add_le_add_right hc _)
      · rw [show a = _ from rfl, ENNReal.add_iSup]
        exact iSup_le fun c => budget_step C (.sample c)
  | query i ps k ih =>
      intro h hr ha
      cases hs : answer h i ps with
      | none => simp [accBad, hs]
      | some rows =>
          have step : Next h (.query i ps k) _ _ := .query hs
          have ⟨hr', ha'⟩ := next_valid step hr ha
          refine finish_group C S hr ha (Or.inr ⟨i, ps, k, rfl⟩) ?_ (budget_step C step)
          by_cases hstop : S.stop h = true
          · simp [accBad, hstop]
          · simpa [accBad, hs, hstop, esc] using (ih rows _ hr' ha').2

/-- From a reachable boundary in failure, the probability of bad acceptance is at most the
largest continuation budget. -/
theorem certG_interactive_le (C : CertG P G) (S : Strategy) {h p}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hd : C.D h) :
    accBad S G h p ≤ budget C h p :=
  (accBad_le_aux C S p h hr ha).1 hb hd

end MldsaGkr.Proof.Interactive
