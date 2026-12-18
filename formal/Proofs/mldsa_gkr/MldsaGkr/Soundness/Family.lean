import MldsaGkr.Proof.Rom.Seeds

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash
open scoped ENNReal

variable {P : Verifier.Digest → VerifierProgram Bool} {G : Verifier.Digest → List Ev → Prop}
variable (C : ∀ d, CertG (P d) (G d))

/-- **Failure for every statement**: past a statement's root, its certificate's failure on the rest. -/
def anyD (h : List Ev) : Prop :=
  ∃ x, innerRoot x <+: h ∧ (C x).D (h.drop (innerRoot x).length)

open Classical in
/-- The escape bound for every statement: its certificate's past its root, `0` elsewhere. -/
noncomputable def anyError (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x, innerRoot x <+: h then
    (C hx.choose).ε (h.drop (innerRoot hx.choose).length)
  else 0

theorem anyD_iff (x : Verifier.Digest) (h' : List Ev) :
    anyD C (innerRoot x ++ h') ↔ (C x).D h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := innerRoot_eq_of_prefix hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

theorem anyError_eq (x : Verifier.Digest) (h' : List Ev) :
    anyError C (innerRoot x ++ h') = (C x).ε h' := by
  unfold anyError
  split
  · rename_i hx
    rw [innerRoot_eq_of_prefix hx.choose_spec (List.prefix_append _ _)]
    simp
  · rename_i hx
    exact absurd ⟨x, List.prefix_append _ _⟩ hx

/-- A doomed history is past a root. -/
theorem splitD {h : List Ev} (hD : anyD C h) :
    ∃ x h', h = innerRoot x ++ h' ∧ (C x).D h' := by
  obtain ⟨x, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', rfl, by simpa using hD⟩

/-- **A good run of some statement**: past a statement's root, a good run of its verifier. -/
def anyG (G : Verifier.Digest → List Ev → Prop) (h : List Ev) : Prop :=
  ∃ x h', h = innerRoot x ++ h' ∧ G x h'

/-- **The certificate of every statement.** -/
noncomputable def familyCert : CertG (guardedFamily P) (anyG G) where
  D := anyD C
  ε := anyError C
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := splitD C hD
    have hax := after_digestRoot P x
    rw [List.append_assoc, anyD_iff]
    exact (C x).read e
      (reachable_drop hax (commits_innerRoot x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := splitD C hD
    have hax := after_digestRoot P x
    rw [List.append_assoc, anyD_iff]
    exact (C x).grind
      (reachable_drop hax (commits_innerRoot x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w r k word hr ha hw hD
    obtain ⟨x, h', rfl, hDx⟩ := splitD C hD
    have hax := after_digestRoot P x
    rw [List.append_assoc, anyD_iff]
    exact (C x).commit word
      (reachable_drop hax (commits_innerRoot x) hr h' rfl) (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h q hr hb ha hq hD
    obtain ⟨x, h', rfl, hDx⟩ := splitD C hD
    have hax := after_digestRoot P x
    rw [esc_drop (h₀ := innerRoot x) (commits_innerRoot x) (anyD_iff C x), anyError_eq]
    exact (C x).group (reachable_drop hax (commits_innerRoot x) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hq hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := splitD C hD
    have hax := after_digestRoot P x
    exact ⟨x, h', rfl, (C x).final
      (reachable_drop hax (commits_innerRoot x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx⟩

theorem grindBits_root (x : Verifier.Digest) (h' : List Ev) :
    grindBits (innerRoot x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]


theorem family_discount {e : ℝ≥0∞}
    (bound : ∀ d h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C d).ε h ≤ e) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (familyCert C).ε h ≤ e := by
  simp only [familyCert]
  by_cases hx : ∃ x, innerRoot x <+: h
  · obtain ⟨x,t,he⟩ := hx
    subst h
    rw [anyError_eq,grindBits_root]
    exact bound _ _
  · have hz : anyError C h = 0 := dite_eq_right hx
    rw [hz,mul_zero]
    exact zero_le

theorem family_root (P : Verifier.Digest → VerifierProgram Bool) (d) :
    RootOk (guardedFamily P) (innerRoot d) := by
  have ha := after_digestRoot P d
  exact ⟨reachable_of_after_reads _ ha,boundary_map_read (by simp),
    grindBits_map_read _,commits_innerRoot d,by simp [ha]⟩

theorem family_node (P : Verifier.Digest → VerifierProgram Bool) (d) :
    nodeAt (guardedFamily P) (innerRoot d) = P d := by simp [nodeAt,after_digestRoot]

end MldsaGkr
