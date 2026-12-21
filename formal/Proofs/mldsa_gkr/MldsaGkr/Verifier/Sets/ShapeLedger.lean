import MldsaGkr.Verifier.Sets.Execution
import MldsaGkr.Verifier.Sets.FixedTables
import MldsaGkr.Verifier.Commitments

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

def groups (v : Variant) (p : Nat) : List GroupRow :=
  (Data.runs v p).flatMap fun (g,k,r) => List.replicate r ⟨g,k⟩

def checkedShape (v : Variant) {p : Nat} (s : Schedule p) : Bool :=
  agree (groups v p) (some 0) (programOps v s) &&
    (programOps v s).filterMap Op.commitShape == levelShapes.go true (17+p) (config s) &&
    commitShapeOf (17+p) 1 == some (p+12,64) && validWork (programOps v s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem checkedShape_all {v : Variant} {n p : Nat} {s : Schedule (depth n)}
    (ok : validSize n p = true) (sel : preflight v n = some s) : checkedShape v s = true := by
  obtain ⟨_,rfl,lo,hi⟩ := fixed_domain v ok
  obtain ⟨_,_,_,rfl⟩ := preflight_checked sel
  generalize depth n = k at lo hi ⊢
  cases v <;> interval_cases k <;> decide +kernel

theorem geometry {v : Variant} {n : Nat} {s : Schedule (depth n)}
    (ok : preflight v n = some s) : Profiles.Geometry v (depth n) := by
  obtain ⟨hp,cap,_⟩ := preflight_checked ok
  exact Profiles.geometry v hp.1 (by omega)

end MldsaGkr.Verifier.Sets
