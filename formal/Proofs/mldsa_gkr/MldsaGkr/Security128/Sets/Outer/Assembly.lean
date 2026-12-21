import MldsaGkr.Security128.Sets.Outer.Front
import MldsaGkr.Security128.Outer.Assembly

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open MldsaGkr.Security128.Outer MldsaGkr.Contraction.Sets
open scoped ENNReal

theorem assembled {im : Image} {a : Node} {prog : LeanIsaProgram} {input : PublicInput}
    (st : CommonStatement im a prog input) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 *
        (leanVmCert openingIface strongOpening (frontIface prog input) im.bytecode).ε h ≤ cap ∧
    ∀ v s, Sound.Good prog v s → Sound.ringLead (listMax₀ (verifierLayout prog s).stackLog v.2) ≤ cap := by
  rw [← st.words]
  refine ⟨leanVmCert_bound _ _ _ _ _,fun v s good => ?_⟩
  exact ringLead_le openingIface (prog := prog) (s := s) (ρ := v.2)
    (by delta Sound.μs; rw [← good.1]; exact good.2.2)

end MldsaGkr.Security128.Sets.Outer
