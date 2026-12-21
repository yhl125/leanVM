import MldsaGkr.Soundness.SetsRom.Queries
import MldsaGkr.Soundness.Nonce

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (count_depth programOps)
open MldsaGkr.Verifier (EvOp Fits reachedAfter)
open LeanVM.Protocol.Compile VerifierProgram

variable (p : Params) (hp : Wide p) {n : Nat}

theorem full_fits (ok : Verifier.Sets.validCount (variant p hp) n) (x) :
    Fits (fun _ => True) (programOps (variant p hp) (Profiles.schedule (variant p hp) (depth n)))
      (program p hp n x) :=
  Verifier.Sets.programFit (Verifier.Sets.preflight_eq _ ok) x

/-- Only query groups request work, once per level. -/
theorem work_schedule {d : Nat} (ok : Verifier.Sets.DepthOK (variant p hp) d) :
    let s := Profiles.schedule (variant p hp) d
    Profiles.work (programOps (variant p hp) s) = List.replicate (config s).length 17 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hw,_⟩ := Profiles.geometry (variant p hp) ok.1 (depth_le ok)
  dsimp only
  rw [← hw]
  have empty : Profiles.work (Profiles.prefixOpsFor (variant p hp) d) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro op mem
    cases op with
    | work g => exact ((Profiles.front_ops _ _).1 g mem).elim
    | _ => rfl
  delta programOps Profiles.work
  delta Profiles.work at empty
  rw [List.filterMap_append, empty, List.nil_append]

theorem nonce_cap (ok : Verifier.Sets.validCount (variant p hp) n) {x h}
    (hr : (program p hp n x).Reachable h) : grindBits h ≤ 64 := by
  obtain ⟨q,ha⟩ := reachedAfter hr
  obtain ⟨t,ht,_⟩ := (full_fits p hp ok x).history ha
  cases e : h.getLast? with
  | none => simp [grindBits,e]
  | some last =>
    cases last <;> simp only [grindBits,e,Nat.zero_le]
    rename_i bits
    have inc := List.prefix_append (h.map EvOp) t
    rw [ht] at inc
    have occ : EvOp (Ev.grind bits) ∈ h.map EvOp :=
      List.mem_map_of_mem (f := EvOp) (List.mem_of_getLast? e)
    have mem : bits ∈ Profiles.work (programOps (variant p hp) (Profiles.schedule (variant p hp) (depth n))) :=
      List.mem_filterMap.mpr ⟨_, inc.subset occ, rfl⟩
    rw [work_schedule p hp ((count_depth _ _).mp ok).2, List.mem_replicate] at mem
    omega

end MldsaGkr.Soundness.SetsRom
