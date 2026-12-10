import MldsaGkr.Verifier.ShapeGkr

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open Fits (workOps)

def ResultShape (p : Nat) (k : KeccakResult) : Prop :=
  k.inst.length = p+7 ∧ k.out.length = 25 ∧ k.mid.column = qkeccak ∧
    ∃ slot, slot.length = 6 ∧ k.mid.point = k.inst ++ slot

attribute [local irreducible] sumcheck readScalars sampleChallenges require grindProofOfWork

/-- In every successful return, the singleton middle claim has the tag and the point
    constructed by the verifier. This shape can be used on either failure branch. -/
theorem shapeFit (p : Nat) : Fits (ResultShape p) (keccakOps p) (keccakFrag p) := by
  unfold keccakFrag keccakOps
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun inst hi => (Fits.reads _).seq fun out ho => ?_
  refine Fits.lastSeq (Q := fun x : List ColumnClaim × List E × List E =>
    ∀ mid ∈ x.1, mid.column = qkeccak ∧ ∃ slot, slot.length = 6 ∧ mid.point = inst ++ slot) ?_ ?_
  · unfold verifyKeccak
    simp only
    refine (Fits.grind (grindingBits (keccakSegmentBits+keccakLaneBits))).seq fun _ _ => (Fits.draws keccakSegmentBits).seq fun seg hs =>
      (Fits.draws keccakLaneBits).seq fun lanes _ => Fits.scalar.seq fun v _ => ?_
    have h := keccakLayersFit (p+7) (List.range keccakDepth) (keccakFirstClaim inst seg lanes out v)
    have hl : (keccakFirstClaim inst seg lanes out v).point.length = p+7-4+keccakSegmentBits := by
      simp [keccakFirstClaim,hi,hs]
    rw [List.length_range,hl] at h
    refine h.seq fun c _ => (keccakOpenFit _ _ _ _ _).seq ?_
    rintro ⟨s,ws,b⟩ hslot
    refine Fits.scalar.seq fun w _ => (Fits.check _).seq fun _ _ => ?_
    have h4 := sumcheckFit 3 (by decide) (by decide) c.value (List.replicate 4 none)
    rw [List.length_replicate] at h4
    refine h4.seq ?_
    rintro ⟨low,b⟩ _
    refine (keccakOpenFit _ _ _ _ _).seq ?_
    rintro ⟨slot,ws,v⟩ _
    refine (Fits.reads _).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ ?_
    intro mid hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl,s,hslot,by simp⟩
  · rintro ⟨mids,pt,sv⟩ hm
    dsimp only
    split
    next mid => exact Fits.pure _ ⟨hi,ho,hm mid (by simp)⟩
    next => exact Fits.fail

theorem shape_of_return {p h k} (hr : (keccakFrag p).after h = some (.ret k)) : ResultShape p k := by
  obtain ⟨_,_,hf⟩ := (shapeFit p).history hr
  cases hf
  assumption

end MldsaGkr.Proof.Keccak
