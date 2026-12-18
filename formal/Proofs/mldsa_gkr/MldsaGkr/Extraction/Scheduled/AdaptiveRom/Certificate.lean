import MldsaGkr.Extraction.Scheduled.AdaptiveRom.Program

namespace MldsaGkr.Extraction.Scheduled.Adaptive
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound VerifierProgram MldsaGkr.Verifier
open scoped ENNReal

variable {d : Digest256} {G : Tag → List Ev → Prop}

private theorem prepend {k : E → VerifierProgram Bool} {x : E} {t : List Ev}
    (hr : (k x).Reachable t) : (read k).Reachable (.read x :: t) := by
  induction hr with
  | nil => exact .read x .nil rfl
  | read y _ ha ih => exact .read y ih ha
  | sample c _ ha ih => exact .sample c ih ha
  | grind _ ha ih => exact .grind ih ha
  | commit w _ ha hw ih => exact .commit w ih ha hw
  | query _ ha ans ih => exact .query ih ha ans

private theorem branch {h : List Ev} {p : VerifierProgram Bool}
    (ha : (combined d).after h = some p) : h = [] ∨ ∃ x t, h = Ev.read x :: t := by
  rcases h with _ | ⟨e, t⟩
  · exact Or.inl rfl
  cases e <;> simp [combined, after] at ha ⊢

private theorem switch_read {k l : E → VerifierProgram Bool} {x : E} {t : List Ev}
    {p : VerifierProgram Bool} (he : k x = l x)
    (hr : (read k).Reachable (.read x :: t)) (ha : (read k).after (.read x :: t) = some p) :
    (read l).Reachable (.read x :: t) ∧ (read l).after (.read x :: t) = some p := by
  have ha₀ : (read k).after [Ev.read x] = some (k x) := by simp [after]
  have r := reachable_drop ha₀ rfl hr t rfl
  rw [after, he] at ha
  exact ⟨prepend (he ▸ r), ha⟩

private theorem transport {x : E} {t : List Ev} {p : VerifierProgram Bool}
    (hr : (combined d).Reachable (.read x :: t))
    (ha : (combined d).after (.read x :: t) = some p) :
    (fixed (selectTag x) d).Reachable (.read x :: t) ∧
    (fixed (selectTag x) d).after (.read x :: t) = some p := by
  rw [factor]
  exact switch_read (k := fun y ↦ continuation (selectTag y) d y) rfl hr ha

/-- Selection changes neither the history passed to a predicate nor its first event. -/
def onRead {α : Sort _} (other : α) (f : Tag → List Ev → α) (h : List Ev) : α :=
  match h with
  | .read x :: _ => f (selectTag x) h
  | _ => other

variable (C : ∀ i, CertG (fixed i d) (G i))

private def doomed (h : List Ev) :=
  onRead (h = []) (fun i ↦ (C i).D) h

private theorem escape (x : E) (t : List Ev) (p : VerifierProgram Bool) :
    esc (doomed C) (.read x :: t) p = esc (C (selectTag x)).D (.read x :: t) p := by
  let tail := fun l ↦ (C (selectTag x)).D (.read x :: l)
  have drop (D : List Ev → Prop) (eq : ∀ l, D (.read x :: l) ↔ tail l) :
      esc D (.read x :: t) p = esc tail t p :=
    esc_drop (h₀ := [.read x]) rfl eq t p
  exact (drop (doomed C) (fun _ ↦ Iff.rfl)).trans
    (drop (C (selectTag x)).D (fun _ ↦ Iff.rfl)).symm

/-- Only the initial read needs all the start rules. Later steps use one fixed certificate. -/
noncomputable def glue (init : ∀ i, (C i).D []) :
    CertG (combined d) (onRead False G) where
  D := doomed C
  ε := onRead 0 fun i ↦ (C i).ε
  read := by
    intro h k y hr ha hd
    rcases branch ha with rfl | ⟨x, t, rfl⟩
    · exact (C (selectTag y)).read y .nil (by rw [factor, after]) (init _)
    obtain ⟨r, a⟩ := transport hr ha
    exact (C (selectTag x)).read y r a hd
  grind := by
    intro h b k hr ha hd
    rcases branch ha with rfl | ⟨x, t, rfl⟩
    · simp [combined, after] at ha
    obtain ⟨r, a⟩ := transport hr ha
    exact (C (selectTag x)).grind r a hd
  commit := by
    intro h ht w r k word hr ha hw hd
    rcases branch ha with rfl | ⟨x, t, rfl⟩
    · simp [combined, after] at ha
    obtain ⟨reach, a⟩ := transport hr ha
    exact (C (selectTag x)).commit word reach a hw hd
  group := by
    intro h p hr hb ha hq hd
    rcases branch ha with rfl | ⟨x, t, rfl⟩
    · obtain rfl := Option.some.inj ha
      simp [combined] at hq
    obtain ⟨r, a⟩ := transport hr ha
    rw [escape]
    exact (C (selectTag x)).group r hb a hq hd
  final := by
    intro h hr ha hd
    rcases branch ha with rfl | ⟨x, t, rfl⟩
    · simp [combined, after] at ha
    obtain ⟨r, a⟩ := transport hr ha
    exact (C (selectTag x)).final r a hd

theorem glue_discount (init : ∀ i, (C i).D [])
    (bound : ∀ i h, (2 : ℝ≥0∞)⁻¹ ^ min (Compile.grindBits h) 64 * (C i).ε h ≤ (2 : ℝ≥0∞)⁻¹ ^ 128)
    (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (Compile.grindBits h) 64 * (glue C init).ε h ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  simp only [glue, onRead]
  split
  · exact bound _ _
  · rw [mul_zero]
    exact zero_le

theorem combined_rows : RowsFit (guardedFamily combined) := by
  apply Rows.rowsFit (Q := fun _ ↦ True)
  apply rows_readWords
  intro ws x
  have hr := program_rows (count (selectTag x)) (scheduleFor (count (selectTag x)))
    (digestOfLanes ws)
  rw [← program_eq_verifier] at hr
  change Rows _ (fixed (selectTag x) (digestOfLanes ws)) at hr
  rw [factor] at hr
  exact hr x

end MldsaGkr.Extraction.Scheduled.Adaptive
