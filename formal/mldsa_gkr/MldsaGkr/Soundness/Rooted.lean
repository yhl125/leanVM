import MldsaGkr.Soundness.Ledger
import LeanVM.Protocol.Compile.SpecRules.Cert

namespace MldsaGkr
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

noncomputable def closeRoot {P : VerifierProgram Bool} {G : List Ev → Prop} {e}
    (F : Spec P (fun h => h=[]) (fun b h => b=false ∨ G h) e 0 0) :=
  F.mono (Pre' := fun _ => False) (Post' := fun b h => b=false ∨ G h)
    (fun _ => False.elim) (fun _ _ good => good) (le_refl e) (le_refl 0) (le_refl 0)

theorem rooted_discount {P : VerifierProgram Bool} {G : List Ev → Prop} {e}
    (F : Spec P (fun h => h=[]) (fun b h => b=false ∨ G h) e 0 0) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ grindBits h * (closeRoot F).toCertG.ε h ≤ e :=
  (closeRoot F).toCertG_bound (fun _ => (F.start_V [] rfl).trans zero_le) h

/-- Outside reachable histories the closed certificate charges zero. -/
theorem capped_discount {P : VerifierProgram Bool} {G : List Ev → Prop} {e L}
    (F : Spec P (fun _ => False) (fun b h => b=false ∨ G h) e L 0)
    (cap : ∀ {h}, P.Reachable h → grindBits h ≤ 64)
    (bound : ∀ h, (2:ℝ≥0∞)⁻¹^grindBits h * F.toCertG.ε h ≤ e) (h) :
    (2:ℝ≥0∞)⁻¹^min (grindBits h) 64 * F.toCertG.ε h ≤ e := by
  by_cases reached : P.Reachable h
  · simpa only [Nat.min_eq_left (cap reached)] using bound h
  · change _ * Spec.certε _ h ≤ _
    simp [Spec.certε,reached]

end MldsaGkr
