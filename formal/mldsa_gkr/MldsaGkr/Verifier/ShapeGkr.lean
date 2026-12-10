import MldsaGkr.Verifier.ShapeFront
namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open Fits (workOps)
attribute [local irreducible] sumcheck readScalars sampleChallenges require grindProofOfWork

def productPlan (p : Nat) := workOps (grindingBits (2^p*5720)) ++ [.draw] ++ reads 6 ++
  Data.productRhos.flatMap fun rho => productOps (rho+p) 0

theorem productFit (p : Nat) : Fits (fun _ => True) (productPlan p) (productFrag p) := by
  unfold productFrag productPlan
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => Fits.sample.seq fun _ _ => (Fits.reads 6).seq fun roots hr =>
    (Fits.check _).seq fun _ _ => ?_
  have he : Data.productRhos.length = 6 := by decide
  have hzip := List.map_fst_zip (l₁ := Data.productRhos) (l₂ := roots) (by lia)
  have heq := congrArg (List.flatMap (fun rho => productOps (rho+p) 0)) hzip
  rw [List.flatMap_map] at heq
  change Fits _ (Data.productRhos.flatMap (fun rho => productOps (rho+p) 0)) _
  rw [← heq]
  refine (mapFit (fun pair : Nat × E => (productLevelFit (pair.1+p) ([],pair.2))) _).lastSeq ?_
  exact fun _ _ => Fits.pure _ trivial

def keccakLayerOps (n : Nat) := reads productBits ++ workOps (grindingBits (productBits-1)) ++
  [.draw] ++ rounds 2 n ++ rounds 3 keccakLocalBits ++ reads 3 ++ [.draw]

theorem keccakLayerFit (p step : Nat) (c : KeccakClaim) :
    Fits (fun d : KeccakClaim => d.point.length = c.point.length)
      (keccakLayerOps c.point.length) (verifyKeccakLayer p step c) := by
  unfold keccakLayerOps verifyKeccakLayer
  simp only [List.append_assoc]
  refine (Fits.reads productBits).seq fun _ _ => (Fits.check _).seq fun _ _ => (Fits.grind (grindingBits (productBits-1))).seq fun _ _ =>
    Fits.sample.seq fun _ _ => ?_
  have norm (v : E) := sumcheckFit 3 (by decide) (by decide) v (c.point.map some)
  have pos (v : E) := sumcheckFit 4 (by decide) (by decide) v (List.replicate keccakLocalBits none)
  simp only [List.length_map,List.length_replicate] at norm pos
  refine (norm _).seq ?_
  rintro ⟨x,v⟩ hx
  refine (pos _).seq ?_
  rintro ⟨y,w⟩ _
  exact (Fits.reads 3).seq fun _ _ => (Fits.check _).seq fun _ _ =>
    (Fits.grind (grindingBits 2)).seq fun _ _ => Fits.sample.lastSeq fun _ _ => Fits.pure _ hx

theorem keccakLayersFit (p : Nat) (steps : List Nat) (c : KeccakClaim) :
    Fits (fun d : KeccakClaim => d.point.length = c.point.length)
      ((List.replicate steps.length (keccakLayerOps c.point.length)).flatten) (keccakLayers p steps c) := by
  induction steps generalizing c with
  | nil => exact Fits.pure _ rfl
  | cons j js ih =>
    unfold keccakLayers
    rw [List.length_cons,List.replicate_succ,List.flatten_cons]
    refine (keccakLayerFit p j c).seq fun c' hc => ?_
    simpa only [hc] using ih c'

theorem keccakOpenFit (p : Nat) (c : KeccakClaim) (f n : Nat) (v : E) :
    Fits (fun x : List E × List E × E => x.1.length = qkeccakSlotBits)
      (rounds 2 qkeccakSlotBits) (keccakOpen p c f n v) := by
  unfold keccakOpen
  have h := sumcheckFit 3 (by decide) (by decide) v (List.replicate qkeccakSlotBits none)
  simp only [List.length_replicate] at h
  refine h.lastSeq ?_
  rintro ⟨slot,claim⟩ hslot
  exact Fits.pure _ hslot

def keccakOps (p : Nat) := workOps (grindingBits (p+7)) ++ draws (p+7) ++ reads 25 ++
  draws keccakSegmentBits ++ draws keccakLaneBits ++ reads 1 ++
  (List.replicate keccakDepth (keccakLayerOps (p+7-4+keccakSegmentBits))).flatten ++
  rounds 2 qkeccakSlotBits ++ reads 1 ++ rounds 2 4 ++ rounds 2 qkeccakSlotBits ++ reads kBits

theorem keccakFit (p : Nat) : Fits (fun _ => True) (keccakOps p) (keccakFrag p) := by
  unfold keccakFrag keccakOps
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun inst hi => (Fits.reads _).seq fun out _ => ?_
  refine Fits.lastSeq (Q := fun _ => True) ?_ ?_
  · unfold verifyKeccak
    simp only
    refine (Fits.grind (grindingBits (keccakSegmentBits+keccakLaneBits))).seq fun _ _ =>
      (Fits.draws keccakSegmentBits).seq fun seg hs => (Fits.draws keccakLaneBits).seq fun lanes _ => Fits.scalar.seq fun v _ => ?_
    have h := keccakLayersFit (p+7) (List.range keccakDepth) (keccakFirstClaim inst seg lanes out v)
    have hl : (keccakFirstClaim inst seg lanes out v).point.length = p+7-4+keccakSegmentBits := by
      simp [keccakFirstClaim,hi,hs]
    rw [List.length_range,hl] at h
    refine h.seq fun c _ => ?_
    refine (keccakOpenFit _ _ _ _ _).seq ?_
    rintro ⟨s,ws,b⟩ _
    refine Fits.scalar.seq fun _ _ => (Fits.check _).seq fun _ _ => ?_
    have h4 := sumcheckFit 3 (by decide) (by decide) c.value (List.replicate 4 none)
    rw [List.length_replicate] at h4
    refine h4.seq ?_
    rintro ⟨low,b⟩ _
    refine (keccakOpenFit _ _ _ _ _).seq ?_
    rintro ⟨slot,ws,v⟩ _
    exact (Fits.reads _).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial
  · rintro ⟨mid,pt,sv⟩ _
    dsimp only
    split <;> first | exact Fits.pure _ trivial | exact Fits.fail

end MldsaGkr.Verifier
