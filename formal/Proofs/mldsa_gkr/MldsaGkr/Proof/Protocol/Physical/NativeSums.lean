import MldsaGkr.Proof.Protocol.NativeSums
import MldsaGkr.Proof.Protocol.Physical.LinearBits

namespace MldsaGkr.Proof.Protocol.Physical

variable {A : Type*}
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency TerminalDraw
open MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

open Profiles (Variant)
open Verifier.Sets (flatIds)
variable (v : Variant)

theorem dim_le {k : Nat} (hk : k ∈ flatIds) : LocalWiring.dim v k ≤ locationDim := by
  have all : ∀ id ∈ flatIds, LocalWiring.dim v id ≤ locationDim := by cases v <;> decide +kernel
  exact all k hk

def familyAt (tau : List E) (bit : Nat → E) (one : E) (k : Nat) :=
  ∑ j : Fin (2^LocalWiring.dim v k), eqAt (tau.take (LocalWiring.dim v k)) j * Verifier.Sets.incidence v bit one k j

set_option maxRecDepth 8192 in
theorem constraintRows_sum (rhs : Bool) (bit : Nat → E) (theta : Array E) (tau : List E)
    (ht : tau.length = locationDim) :
    Verifier.Sets.flatTerm v rhs bit theta tau = (flatIds.map fun k =>
      theta.getD k 0 * familyAt v tau bit (if rhs then 1 else 0) k).sum := by
  let one : E := if rhs then 1 else 0
  delta Verifier.Sets.flatTerm
  change forIn (m := Id) flatIds (0:E) _ = _
  rw [←zero_add ((flatIds.map _).sum)]
  apply list_steps
  intro k mem s
  let pt := tau.take (LocalWiring.dim v k)
  have len : pt.length = LocalWiring.dim v k := by simp [pt,ht,dim_le v mem]
  let weight := fun (j : Nat) => eqAt pt j * Verifier.Sets.incidence v bit one k j
  change (do let b ← forIn [:(eqKernel pt).toArray.size] (0:E) _
             pure (ForInStep.yield (s+theta.getD k 0*b)) : Id (ForInStep E)) = _
  have size : (eqKernel pt).toArray.size = 2^LocalWiring.dim v k := by simp [eqKernel_length,len]
  rw [range_steps _ _ weight 0]
  · simp only [size,zero_add,Finset.sum_range]
    rfl
  · intro j hj a
    have hj' : j < 2^pt.length := by simpa only [List.size_toArray,eqKernel_length] using hj
    have ker : (eqKernel pt).toArray.getD j 0 = eqAt pt j :=
      (kernelTap_eq pt j).trans (ite_eq_left hj')
    simp only [weight,←ker]
    rfl

end
end MldsaGkr.Proof.Protocol.Physical
