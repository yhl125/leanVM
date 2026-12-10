import MldsaGkr.Soundness.History

namespace MldsaGkr

variable {p : Nat}
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Sound Finset

open Classical in
/-- WHIR on the supplied codes, starting from the three pooled inner claims. -/
noncomputable def stackedSpec {s : Schedule p} (hs : Checked p s) (claims : List StackClaim)
    (hm : ∀ c ∈ claims, IsMultiaffine (16+p) c.1) (Bad : Column (16+p) → Prop) :
    Spec (openingG s claims)
      (fun h => StackedPre (16+p) 1 ((codes s 0).thr 0) claims Bad (commits h))
      (fun tr h => traceGood (codes s) 0 (lvl0Pred (16+p) Bad) tr (commits h))
      εmsg (eBatch claims.length s.ℓ₀) 0 := by
  let μ := 16+p
  let Pre := fun h => StackedPre μ 1 ((codes s 0).thr 0) claims Bad (commits h)
  let w := fun ρ : E => fun point => dot (powers ρ claims.length) (claims.map fun c => c.1 point)
  let t := fun ρ : E => dot (powers ρ claims.length) (claims.map (·.2))
  have F := root_facts hs
  have hμ : laneBits ≤ μ := by change 6 ≤ 16+p; lia
  have S0 : Spec VerifierProgram.sampleChallenge Pre
      (fun ρ h => WhirPre μ 1 (codes s 0) (w ρ) (t ρ) Bad (commits h))
      εmsg (eBatch claims.length s.ℓ₀ + 0) 0 :=
    Spec.sampleE (eBatch claims.length s.ℓ₀) fun h hp => by
      have finite := (candidate_bound hs (wordOf (commits h) 0)).1
      have badFin : {q ∈ Candidates μ 1 ((codes s 0).thr 0) (wordOf (commits h) 0) | Bad q}.Finite :=
        finite.subset fun _ hq => hq.1
      rw [eBatch, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun ρ hρ => ?_).trans
        ((card_batch_bad_le claims _ badFin (by intro q hq; exact hp.2 q hq.1 hq.2)).trans ?_)))
      · simp only [mem_filter, mem_univ, true_and, commits_sample] at hρ ⊢
        by_contra missing
        exact hρ ⟨shapeOK_of_shapeOK₀ F.columns F.rate F.fold hp.1, hp.1.1,
          fun q hq hb hh => missing ⟨q, ⟨hq,hb⟩,hh⟩⟩
      · rw [mul_comm]
        exact Nat.mul_le_mul_left _ ((Set.ncard_le_ncard (by intro q hq; exact hq.1) finite).trans
          (candidate_bound hs _).2)
  have levels (ρ : E) : Spec
      (whirLevelsG μ laneBits (w ρ) 0 (config s) ⟨t ρ,[],[]⟩)
      (fun h => WhirPre μ 1 (codes s 0) (w ρ) (t ρ) Bad (commits h))
      (fun tr h => traceGood (codes s) 0 (lvl0Pred μ Bad) tr (commits h)) εmsg 0 0 :=
    (levelsSpec (ℓ₀ := laneBits) (isMultiaffine_batched claims hm ρ) hμ (roundBounds hs)
      (config s) 0 0 (checked_ladder hs) (lvl0Pred μ Bad) (predStable_lvl0Pred μ Bad) ⟨t ρ,[],[]⟩).mono
      (fun h hp => levelPre_zero _ F.columns F.rate F.fold hμ F.start _ _ Bad (commits h)
        hp.1 hp.2.1 hp.2.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  have guardSpec : Spec (VerifierProgram.require (StackedOk claims)) Pre (fun _ => Pre)
      εmsg (eBatch claims.length s.ℓ₀ + 0) (eBatch claims.length s.ℓ₀ + 0) :=
    Spec.require fun _ hp _ => hp
  let all := (guardSpec.bind fun _ => S0.bind levels).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (show eBatch claims.length s.ℓ₀ + 0 ≤ eBatch claims.length s.ℓ₀ by simp) le_rfl
  apply all.congr
  have rootFold : ((config s).head?.map (·.fold)).getD 0 = laneBits := by
    obtain ⟨lv,rest,he,hk,_⟩ := root_geometry hs
    simp [he,hk,laneBits]
  unfold openingG
  rw [rootFold]
  rfl

end MldsaGkr
