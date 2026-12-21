import MldsaGkr.Security128.Sets.Outer.Assembly
import MldsaGkr.Security128.Outer.Family

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open MldsaGkr.Security128.Outer MldsaGkr.Contraction.Sets
open scoped ENNReal

/-- The root reads the length, all words, and four input lanes. The last bound
covers every history, including ones off this statement or ending in rejection. -/
theorem family {im : Image} {a : Node} {prog : LeanIsaProgram} {input : PublicInput}
    (st : CommonStatement im a prog input) (h : List Ev) :
    (Sound.stmtHistory (prog,input)).length = 2^25 + 5 ∧
    anyε openingIface strongOpening (Sound.stmtHistory (prog,input) ++ h) =
      (stmtCert openingIface strongOpening prog input).ε h ∧
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 *
      (stmtCert openingIface strongOpening prog input).ε h ≤ cap ∧
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (anyCert openingIface strongOpening).ε h ≤ cap := by
  have assm := (assembled st h).1
  rw [← st.words] at assm
  exact ⟨(Sound.length_stmtHistory _).trans (congrArg (· + 5) (program_facts st).2.2.2.2.1),
    anyε_eq _ _ _ _,assm,anyCert_bound _ _ h⟩

end MldsaGkr.Security128.Sets.Outer
