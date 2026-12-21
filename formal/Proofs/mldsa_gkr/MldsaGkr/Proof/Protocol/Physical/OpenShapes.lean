import MldsaGkr.Proof.Keccak.Sets.Shape
import MldsaGkr.Proof.Protocol.OpenShapes
import MldsaGkr.Proof.Protocol.Physical.RowReads
import MldsaGkr.Proof.Protocol.Physical.ReturnShapes

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open LeanVM.Protocol.KeccakGkr
open MldsaGkr.Verifier MldsaGkr.Reduction
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
noncomputable section

def openingShape (v : Variant) (d : Nat) (os : List RowOpening) :=
  os.length = (layout v).openings ∧ ∀ o ∈ os, o.position.length = d

private theorem report_shape (v : Variant) {d} (r : List E) (hl : r.length = Row.dim v d)
    (cols : List (List E)) : openingShape v d (reportedOpen v r cols) := by
  constructor
  · rw [reportedOpen,List.length_map]
    exact (Verifier.Sets.row_dimensions v).2.2.2.2.1
  · intro o ho
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ho
    simp [hl,Row.dim]

theorem row_returns (v : Variant) (d : Nat) (β : E) (leaves : List PointClaim) :
    RetOK (openingShape v d) (Verifier.Sets.rowcheckFrag v d β leaves) := by
  delta Verifier.Sets.rowcheckFrag
  refine RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ => ?_
  refine (fits_returns (sumcheckFit 5 (by decide) (by decide) _ (List.replicate (Row.dim v d) none))).bind
    fun ⟨r,c⟩ hr => ?_
  refine (mapM_returns (fun t : Verifier.Sets.Data.RowTemplate => t.columns-t.views) List.length
    (fun t => RetOK.readN _) (Verifier.Sets.Data.rowTemplates v)).bind fun xs _ =>
    (RetOK.readN 11).bind fun sb _ => RetOK.bind_true fun _ => RetOK.ret ?_
  apply report_shape v r
  simpa using hr

open Verifier.Sets (laneHeight laneArg lane_height)
def keccakShape (p : Params) (hp : Wide p) (d : Nat) (k : KeccakResult) :=
  Keccak.Sets.ResultShape p hp d k ∧ k.point.length = laneHeight (variant p hp) d+6 ∧ k.slices.length = 64

theorem keccak_returns (p : Params) (hp : Wide p) (d : Nat) :
    RetOK (keccakShape p hp d) (Verifier.Sets.keccakFrag (variant p hp) d) := by
  intro h k hs
  have e := Protocol.keccak_returns (laneArg (variant p hp) d) h k hs
  refine ⟨Keccak.Sets.shape_of_return p hp d hs,?_,e.2.2⟩
  rw [←lane_height]
  exact e.2.1

end
end MldsaGkr.Proof.Protocol.Physical
