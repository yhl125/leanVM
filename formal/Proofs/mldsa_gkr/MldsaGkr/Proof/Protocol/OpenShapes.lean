import LeanVM.Protocol.Keccak.Phase
import MldsaGkr.Proof.Protocol.FrontGkr

namespace MldsaGkr.Proof.Protocol
open LeanVM.Protocol.KeccakGkr
open MldsaGkr.Verifier MldsaGkr.Reduction
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
noncomputable section

def openingShape (p : Nat) (os : List RowOpening) :=
  os.length = 615 ∧ ∀ o ∈ os, o.position.length = p

private theorem report_shape {p} (r : List E) (hl : r.length = 14+p) (xs : List (List E)) (sb : List E)
    (hs : OwnShape xs) (hb : sb.length = 11) : openingShape p (reportedOpen r xs sb) := by
  have hzip : (Verifier.tables.zip xs).map Prod.snd = xs := by
    apply List.map_snd_zip
    rw [ownShape_len hs]; decide
  have size := congrArg (fun ls : List (List E) => (ls.map List.length).sum) hzip
  simp only [List.map_map] at size
  have count : (xs.map List.length).sum = 604 := by rw [hs]; decide +kernel
  constructor
  · simp only [reportedOpen,List.length_append,List.length_flatMap,List.length_map,List.length_zipIdx,
      hb,show 615=604+11 by decide]
    simpa only [List.length_map,List.length_zipIdx,Function.comp_def] using congrArg (·+11) (size.trans count)
  · intro o ho
    simp only [reportedOpen,List.mem_append,List.mem_flatMap,List.mem_map] at ho
    rcases ho with ⟨_,_,v,_,rfl⟩|⟨v,_,rfl⟩ <;> simp [ownOpen,sbOpen,hl]

theorem row_returns (p : Nat) (β : E) (leaves : List PointClaim) :
    RetOK (openingShape p) (rowcheckFrag p β leaves) := by
  unfold rowcheckFrag
  refine RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ => ?_
  refine (fits_returns (sumcheckFit 5 (by decide) (by decide) _ (List.replicate (14+p) none))).bind
    fun ⟨r,c⟩ hr => ?_
  refine (mapM_returns (fun t : Data.RowTemplate => t.columns-t.views) List.length
    (fun t => RetOK.readN _) Data.rowTemplates).bind fun xs hs =>
    (RetOK.readN 11).bind fun sb hb => RetOK.bind_true fun _ => RetOK.ret ?_
  apply report_shape r _ xs sb hs hb
  simpa using hr

def keccakShape (p : Nat) (k : KeccakResult) :=
  Keccak.ResultShape p k ∧ k.point.length = p+13 ∧ k.slices.length = 64

private theorem retOK_verifyKeccak (h : ℕ) (inst : List E) (output inputs : List E × E) :
    RetOK (fun r : List E × List E ↦ r.1.length = h + 6 ∧ r.2.length = 64)
      (verifyKeccak h inst output inputs) := by
  rw [verifyKeccak_eq]
  unfold gkrProg
  simp only [VerifierProgram.bind_eq]
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ ?_
  unfold openTail
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact (retOK_sumcheck 3 _ _).bind fun r hr ↦ (RetOK.readN kBits).bind fun sl hsl ↦
    RetOK.bind_true fun _ ↦ RetOK.ret ⟨by
      rw [hr, List.length_replicate, show qkeccakSlotBits = 6 by decide], hsl⟩

theorem keccak_returns (p : Nat) : RetOK (keccakShape p) (keccakFrag p) := by
  have right : RetOK (fun k : KeccakResult => k.point.length = p+13 ∧ k.slices.length = 64) (keccakFrag p) := by
    unfold keccakFrag
    refine RetOK.bind_true fun _ => RetOK.bind_true fun inst => RetOK.bind_true fun out =>
      RetOK.bind_true fun a => (retOK_verifyKeccak (p+7) inst (laneClaim a out) ([],0)).bind ?_
    exact fun (_,_) hs => RetOK.ret hs
  exact fun l k ha => ⟨Keccak.shape_of_return ha,right l k ha⟩

end
end MldsaGkr.Proof.Protocol

