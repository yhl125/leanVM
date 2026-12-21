import MldsaGkr.Security128.Front
import MldsaGkr.Soundness.SetsFull.EveryN

namespace MldsaGkr.Security128.SetsInner

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK count_depth)
open MldsaGkr.Verifier (StartsGroup rawError)
open LeanVM.Protocol LeanVM.Protocol.Compile
open MldsaGkr.Soundness
open scoped ENNReal

variable (p : Params) (hp : Wide p)

/-- Keep both parts of a shared draw in one group, with a single repetition count. -/
theorem front128 {d} (ok : DepthOK (variant p hp) d) :
    let v := variant p hp
    Profiles.FrontFacts v d ∧
    (Profiles.groups v d).map Group.row = (Profiles.front v d).map triple ∧
    (∀ t ∈ Profiles.usesOf (Profiles.groups v d), (Profiles.data v).budget.any (·.1 == t.1) = true) ∧
    ∀ b ∈ (Profiles.data v).budget, Profiles.fits (Profiles.groups v d) b.2.1 b.2.2 b.1 = true :=
  ⟨Profiles.front_checked _ ok.1 (depth_le ok), Profiles.front128 _ ok.1 (depth_le ok)⟩

theorem front_use {d b m : ℕ} {key : String} (ok : DepthOK (variant p hp) d)
    (h : (key,b,m) ∈ (Profiles.data (variant p hp)).budget) :
    let xs := (Profiles.usesOf (Profiles.groups (variant p hp) d)).filter (·.1 == key)
    xs ≠ [] ∧ (∀ t ∈ xs, t.2.1 * 2^b ≤ 2^192) ∧ (xs.map (·.2.2)).sum ≤ m :=
  Profiles.front_use _ ok.1 (depth_le ok) h

/-- The observed work and conditional escape use the same entry in the census. -/
theorem per_prefix {n} (tag : Verifier.Sets.validCount (variant p hp) n) {x h q}
    (reach : (SetsRom.program p hp n x).Reachable h) (boundary : Boundary h)
    (after : (SetsRom.program p hp n x).after h = some q) (start : StartsGroup q) :
    ∃ r ∈ SetsRom.prices p hp (depth n), 0 < r.repetitions ∧ r.work = grindBits h ∧
      (SetsFull.cert p hp n x).ε h ≤ rawError r.numerator ∧
      ((SetsFull.cert p hp n x).D h → esc (SetsFull.cert p hp n x).D h q ≤ rawError r.numerator) := by
  have ok := ((count_depth _ _).mp tag).2
  obtain ⟨_,_,_,_,mem,bits,_,cost,escape⟩ := SetsFull.aligned_group p hp tag reach boundary after start
  obtain ⟨r,hr,hw,hnum,hpos⟩ := Profiles.occurrence_class _ ok.1 (depth_le ok) mem
  exact ⟨r,hr,hpos,hw.trans bits,hnum.symm ▸ cost,hnum.symm ▸ escape⟩

end MldsaGkr.Security128.SetsInner
