/- Adapted from leanVM, Protocol/EndToEnd/Sound/Assemble.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Front
import MldsaGkr.Security128.Outer.Ladder

/-! At the sharper price, on precisely the original ghost program and GoodRun. -/
namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)
open scoped ENNReal

set_option maxHeartbeats 800000

attribute [local irreducible] Moves

structure Strong (O : OpeningIface) where
  stackedSpec : ∀ {μ R : ℕ}, Whir.Admissible μ R → ∀ (claims : List StackClaim),
    claims.length ≤ maxStackedClaims → (∀ c ∈ claims, IsMultiaffine μ c.1) →
    ∀ Bad : Column μ → Prop,
    Spec (Whir.Sound.verifyStackedOpeningG μ R claims)
      (fun h ↦ StackedPreOf O.ShapeOK₀ O.thr₀ O.word₀ μ R claims Bad (commits h))
      (fun tr h ↦ O.TraceGood μ R Bad tr (commits h)) cap
      (eBatchOf claims.length (O.listMax₀ μ R)) 0

noncomputable def strongOpening : Strong openingIface where
  stackedSpec h claims _ hcl Bad := deployedStackedSpec h claims hcl Bad

section Phases

variable (O : OpeningIface) (H : Strong O) {ev : List K → List E → E → VerifierProgram Unit}
  {prog : LeanIsaProgram} {input : PublicInput} {pd : Digest256} (F : FrontIface ev prog input pd)
  {s : Sizes} {ρ : ℕ}

open Classical in
/-- The stacked opening uses ring switching's postcondition, candidate separation and the
stack's word and shape. The remaining bad candidate violates the ring claim or a column claim.
Every other bad candidate violates the out-of-domain claim. -/
noncomputable def openingPart (hadm : Whir.Admissible (μs prog s) ρ) (W : Word) (z : List E)
    (y : E) (hsep : OodSep (cands₀ O prog s ρ W) z) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ maxStackedClaims - 2) (r : E × (List E → E)) :
    Spec (Whir.Sound.verifyStackedOpeningG (μs prog s) ρ
        (openClaims (verifierLayout prog s) cl r (oodClaim z y)))
      (fun h ↦ (RingPost (leftBad O prog input s ρ W z y)
          (fun q ↦ ColumnClaimsHold (verifierLayout prog s) cl q) (ringRC prog s) r h ∧
          IsMultilinearFn (μs prog s) (ringSwitchClaim (verifierLayout prog s) r.1 r.2).1) ∧
        WordShape O prog s ρ W h)
      (goodTr O prog input s ρ) cap (eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ)) 0 :=
  if hq : IsMultilinearFn (μs prog s) (ringSwitchClaim (verifierLayout prog s) r.1 r.2).1 then
    (H.stackedSpec hadm (openClaims (verifierLayout prog s) cl r (oodClaim z y))
      (by rw [length_openClaims]; simp only [maxStackedClaims] at hcl ⊢; omega)
      (by
        intro c hc
        simp only [openClaims, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | ⟨c', -, rfl⟩ | rfl
        · exact O.multiaffine_of_multilinear hq
        · exact isMultiaffine_eqEval_any O _ _
        · exact isMultiaffine_eqEval_any O _ _) (badOf prog input s)).mono
      (fun h hp ↦ by
        obtain ⟨⟨hring, -⟩, hW, hshape⟩ := hp
        refine ⟨hshape, ?_⟩
        have hw : O.word₀ (commits h) = W := by
          have := O.shape_word hshape
          rw [hW] at this
          exact (Option.some.inj this).symm
        rw [hw]
        intro q hq' hbad
        have hv := exists_violated_of_ood
          (hsep.mono (Set.inter_subset_left (t := {q | badOf prog input s q})))
          (ringSwitchClaim (verifierLayout prog s) r.1 r.2 ::
            cl.map (·.stackClaim (verifierLayout prog s)))
          (fun q hq hall ↦ hring q
            ⟨mem_oodCands_of_sep hsep hq.1.1 hq.2.1, hq.1.2⟩
            ⟨fun c hc ↦ hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)),
              hall _ List.mem_cons_self⟩) q ⟨hq', hbad⟩
        simpa only [openClaims, List.cons_append] using hv)
      (fun _ _ h ↦ h) le_rfl
      (eBatchOf_mono (by rw [length_openClaims]; simp only [maxStackedClaims] at hcl ⊢; omega) _)
      le_rfl
  else Spec.dead.mono (fun _ hp ↦ hq hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem ringLead_le (hadm : Whir.Admissible (μs prog s) ρ) :
    ringLead (O.listMax₀ (μs prog s) ρ) ≤ cap := by
  have hrow := O.listMax₀_le hadm
  have hsum : ringLead (O.listMax₀ (μs prog s) ρ) =
      ((2 + (maxStackedClaims - 1) * O.listMax₀ (μs prog s) ρ : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [ringLead, eBatchOf, Nat.cast_one, one_mul, ENNReal.div_add_div_same, Nat.cast_add,
      Nat.cast_ofNat]
  rw [hsum]
  refine div_le ?_
  simp only [maxStackedClaims, units]
  omega

open Classical in
/-- **Ring switching, then the stacked opening**, for the front phases' result `r`, the ring's
group and `λ` its lead. -/
noncomputable def ringPart (hadm : Whir.Admissible (μs prog s) ρ) (W : Word) (z : List E) (y : E)
    (hsep : OodSep (cands₀ O prog s ρ W) z) (r : List Verifier.ColumnClaim × List E × List E) :
    Spec ((ringSwitch r.2.1 r.2.2).bind fun y' ↦
        Whir.Sound.verifyStackedOpeningG (μs prog s) ρ
          (openClaims (verifierLayout prog s) r.1 y' (oodClaim z y)))
      (fun h ↦ FrontPost prog s (leftBad O prog input s ρ W z y) r h ∧ WordShape O prog s ρ W h)
      (goodTr O prog input s ρ) cap (ringLead (O.listMax₀ (μs prog s) ρ)) 0 :=
  if hr : r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64 ∧ r.1.length ≤ maxStackedClaims - 2 then
    have hsv : List.ofFn (fun i : Fin 64 ↦ r.2.2.getD i 0) = r.2.2 := by
      apply List.ext_getElem (by simp [hr.2.1])
      intro i h1 h2
      rw [List.getElem_ofFn]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    (Spec.frame (Spec.retInv
      ((ringSpec (leftBad O prog input s ρ W z y)
        (fun q ↦ ColumnClaimsHold (verifierLayout prog s) r.1 q)
        (fun q i ↦ sliceExt (s.τ 5) (qkAt (qkOff prog s) q) r.2.1 i) (fun i ↦ r.2.2.getD i 0)
        (ringRC prog s) (ringClaimBad_stack (ringLayoutHyp_verifierLayout prog s) hr.1 _)
        (leftBad_finite O hadm W z y) (leftBad_ncard_le O hadm W z y)
        (by simpa using div_card_lt_one (N := 2) (by norm_num))
        (εmax := cap) (T := eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ))).congr
        (by rw [hsv]))
      _ (ringSwitch_multilinear (verifierLayout prog s) r.2.1 r.2.2))
      (WordShape O prog s ρ W) (fun h₀ l hl hJ ↦
        ⟨keep_commits (moves_ringSwitch r.2.1 r.2.2) (fun cs ↦ firstWordC cs = some W) h₀ l hl hJ.1,
          keep_commits (moves_ringSwitch r.2.1 r.2.2) (O.ShapeOK₀ (μs prog s) ρ) h₀ l hl hJ.2⟩)
      ).mono (Pre' := fun h ↦ FrontPost prog s (leftBad O prog input s ρ W z y) r h ∧
        WordShape O prog s ρ W h)
      (fun h hp ↦ ⟨fun q hq hG ↦ hp.1.2.2.2 q hq ⟨hG.1, fun i ↦ congrFun hG.2 i⟩, hp.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun y' ↦
      openingPart O H hadm W z y hsep r.1 hr.2.2 y'
  else Spec.dead.mono (fun _ hp ↦ hr ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl

open Classical in
/-- **The front phases, ring switching and the opening** for the bad candidate that remains
after the out-of-domain sample. -/
noncomputable def afterOodPart (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) (W : Word) (z : List E) (y : E)
    (hsep : OodSep (cands₀ O prog s ρ W) z) :
    Spec (frontProg ev (verifierLayout prog s) pd >>= fun r ↦ match r with
        | (claims, keccakPoint, keccakSlices) => ringSwitch keccakPoint keccakSlices >>= fun y' ↦
          match y' with
          | (ringTarget, ringWeight) => Whir.Sound.verifyStackedOpeningG (μs prog s) ρ
            (ringSwitchClaim (verifierLayout prog s) ringTarget ringWeight ::
              claims.map (·.stackClaim (verifierLayout prog s)) ++ [oodClaim z y]))
      (WordShape O prog s ρ W) (goodTr O prog input s ρ) cap cap 0 :=
  (Spec.frame (F.frontSpec s ρ hs hadm (leftBad O prog input s ρ W z y)
      (leftBad_finite O hadm W z y) ((leftBad_ncard_le O hadm W z y).trans (by norm_num))
      (ringLead_le O hadm))
    (WordShape O prog s ρ W) (fun h₀ l hl hJ ↦
      ⟨keep_commits (moves_frontProg hev _ pd) (fun cs ↦ firstWordC cs = some W) h₀ l hl hJ.1,
        keep_commits (moves_frontProg hev _ pd) (O.ShapeOK₀ (μs prog s) ρ) h₀ l hl hJ.2⟩)).mono
    (Pre' := WordShape O prog s ρ W)
    (fun _ hp ↦ ⟨⟨⟨W, hp.1⟩, fun q hq ↦ hq.2⟩, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind'
    fun r ↦ by
      obtain ⟨claims, keccakPoint, keccakSlices⟩ := r
      exact (ringPart O H hadm W z y hsep (claims, keccakPoint, keccakSlices)).congr (by congr 1)

open Classical in
/-- **After the out-of-domain sample**, use the returned claim, the separation of candidates
at the sampled point and the root predicate `RootDoom`. -/
noncomputable def oodThen (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) (ood : StackClaim) :
    Spec (frontProg ev (verifierLayout prog s) pd >>= fun r ↦ match r with
        | (claims, keccakPoint, keccakSlices) => ringSwitch keccakPoint keccakSlices >>= fun y' ↦
          match y' with
          | (ringTarget, ringWeight) => Whir.Sound.verifyStackedOpeningG (μs prog s) ρ
            (ringSwitchClaim (verifierLayout prog s) ringTarget ringWeight ::
              claims.map (·.stackClaim (verifierLayout prog s)) ++ [ood]))
      (OodPost (firstCands (μs prog s) ρ (O.thr₀ (μs prog s) ρ)) (RootDoom O prog s ρ) ood)
      (goodTr O prog input s ρ) cap cap 0 :=
  (Spec.exPre (ι := Word × List E × E) (Pre := fun i h ↦ ood = oodClaim i.2.1 i.2.2 ∧
      OodSep (cands₀ O prog s ρ i.1) i.2.1 ∧ WordShape O prog s ρ i.1 h) fun i ↦
    if hc : ood = oodClaim i.2.1 i.2.2 ∧ OodSep (cands₀ O prog s ρ i.1) i.2.1 then
      (afterOodPart O H F hev hs hadm i.1 i.2.1 i.2.2 hc.2).congr (by rw [hc.1]) |>.mono
        (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ by
      obtain ⟨z, y, hood, -, ⟨hshape, W, hW⟩, hsep⟩ := hp
      have hc : firstCands (μs prog s) ρ (O.thr₀ (μs prog s) ρ) (commits h) = cands₀ O prog s ρ W :=
        firstCands_eq hW
      rw [hc] at hsep
      exact ⟨(W, z, y), hood, hsep, hW, hshape⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- For admissible announced sizes, `verify_execution` commits the stack's root,
takes the out-of-domain sample and continues with `oodThen`. -/
noncomputable def realSpec (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) :
    Spec (veBodyG ev pd (verifierLayout prog s) ρ) (fun _ ↦ False) (goodTr O prog input s ρ) cap
      0 0 :=
  (commitSpec (fun _ h ↦ RootDoom O prog s ρ (commits h)) (μs prog s) ρ
      (verifierLayout prog s).stackLanes
      (oodError_le (O.listMax₀_le hadm) hadm.2.1)).bind' fun _ ↦
    (commitOodSpec (A := O.thr₀) (μs_ne_zero hadm)
        (fun W ↦ ⟨O.candidates_finite W hadm, O.card_candidates_le W hadm⟩)
        (RootDoom O prog s ρ) (Front.oodError_lt_one (O.listMax₀_le hadm) hadm.2.1)
        (le_refl cap)).bind' fun ood ↦
      oodThen O H F hev hs hadm ood

end Phases

/-! ## The whole program -/

section Whole

variable (O : OpeningIface) (H : Strong O) {ev : List K → List E → E → VerifierProgram Unit}
  {prog : LeanIsaProgram} {input : PublicInput} {pd : Digest256} (F : FrontIface ev prog input pd)
  (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))

open Classical in
/-- `verify_execution` after the announced value `a`: `realSpec` at admissible sizes, dead
otherwise. -/
noncomputable def bodySpec (a : Verifier.Layout × ℕ) :
    Spec (veBodyG ev pd a.1 a.2) (fun _ ↦ False) (fun tr h ↦ GoodAt O prog input a tr (commits h))
      cap 0 0 :=
  if h : AdmAt prog a then
    ((realSpec O H F (s := h.choose) (ρ := a.2) hev h.choose_spec.2.1
      (by rw [μs, ← h.choose_spec.1]; exact h.choose_spec.2.2)).congr
      (congrArg (fun l ↦ veBodyG ev pd l a.2) h.choose_spec.1.symm)).mono (fun _ h ↦ h)
      (fun _ _ hg ↦ ⟨h, hg⟩) le_rfl le_rfl le_rfl
  else Spec.dead

/-- For admissible sizes, `bodySpec` has the same predicate `D` as `realSpec` at the chosen sizes. -/
theorem bodySpec_D (a : Verifier.Layout × ℕ) (h : AdmAt prog a) :
    (bodySpec O H F hev a).D = (realSpec O H F (s := h.choose) (ρ := a.2) hev h.choose_spec.2.1
      (by rw [μs, ← h.choose_spec.1]; exact h.choose_spec.2.2)).D := by
  unfold bodySpec
  simp only [h, ↓reduceDIte]
  exact (Spec.mono_D _ _ _ _ _ _).trans (Spec.congr_D _ _)

/-- **The specification of `verify_execution`**, on the claim-list form, returning its data. -/
noncomputable def veSpec (bytecode : List K) :
    Spec (verifyExecutionClaimsG ev bytecode pd) (fun _ ↦ False)
      (fun d h ↦ GoodAt O prog input d.1 d.2 (commits h)) cap 0 0 :=
  (readSizesSpec bytecode (fun _ _ ↦ False)).bind' fun a ↦
    (bodySpec O H F hev a).bind' fun tr ↦
      Spec.ret (Post := fun d h ↦ GoodAt O prog input d.1 d.2 (commits h)) (a, tr)

end Whole

section Program

variable (O : OpeningIface) (H : Strong O) {prog : LeanIsaProgram} {input : PublicInput} {pd : Digest256}
  (F : FrontIface computedBytecodeValue prog input pd)

@[irreducible] noncomputable def leanVmSpec (bytecode : List K) :
    Spec (leanVmVerifierProgram bytecode pd) (fun _ ↦ False)
      (fun b h ↦ b = false ∨ GoodRun O (prog := prog) (input := input) bytecode pd h) cap 0 0 :=
  Spec.congr (leanVmVerifierProgram_eq bytecode pd).symm <|
  Spec.bindNeverRet (leanVmVerifierProgram_cont pd) <|
  Spec.congr (leanVmProgramG_eq bytecode pd) <|
  (Spec.atRoot ((veSpec O H F moves_computedBytecodeValue bytecode).bind' fun d ↦
    Spec.ret (Post := fun r h ↦ GoodAt O prog input r.2.1 r.2.2 (commits h)) (T := 0)
      (true, d)) |>.bind' fun r ↦
    (Spec.ret (Post := fun b h ↦ b = false ∨ GoodRun O (prog := prog) (input := input) bytecode pd h)
      (T := 0) r.1).mono (fun h hp ↦ Or.inr fun d hd ↦ by
        unfold leanVmProgramG at hd
        have h2 := hp.2
        simp only [VerifierProgram.bind_eq] at h2
        rw [h2] at hd
        obtain rfl := (VerifierProgram.ret.inj (Option.some.inj hd))
        exact hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

/-- The predicate `D` is false at the empty history, before the sizes are announced. -/
theorem leanVmSpec_D_nil (bytecode : List K) : ¬ (leanVmSpec O H F bytecode).D [] [] := by
  intro hD
  rw [leanVmSpec] at hD
  erw [Spec.congr_D, Spec.bindNeverRet_D, Spec.congr_D] at hD
  refine hD.elim (fun hD ↦ ?_) (VerifierProgram.not_badAt_nil (vePre_ne_ret bytecode))
  simp only [Spec.bind', Spec.bind_D, VerifierProgram.bind_eq] at hD
  rw [Spec.bindD_none (retSplit_eq_none_of_after rfl (leanVmProgramG_ne_ret bytecode pd))] at hD
  have h1 := hD.1
  rw [Spec.bind_D] at h1
  rw [Spec.bindD_none (retSplit_eq_none_of_after rfl (verifyExecutionClaimsG_ne_ret bytecode pd)), veSpec] at h1
  simp only [Spec.bind', Spec.bind_D] at h1
  exact (Spec.bindD_none (retSplit_eq_none_of_after rfl (readSizes_ne_ret _))).1 h1

/-- Whenever the leanVM verifier accepts with `D` true, the run satisfies `GoodRun`. -/
noncomputable def leanVmCert (bytecode : List K) :
    CertG (leanVmVerifierProgram bytecode pd) (GoodRun O (prog := prog) (input := input) bytecode pd) :=
  (leanVmSpec O H F bytecode).toCertG

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group (`2^-min(b, 64)`), is at most `cap`, the random-oracle theorem's hypothesis. -/
theorem leanVmCert_bound (bytecode : List K) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (leanVmCert O H F bytecode).ε h ≤ cap := by
  by_cases hr : (leanVmVerifierProgram bytecode pd).Reachable h
  · rw [min_eq_left (grindBits_le_of_reachable _ _ hr)]
    exact Spec.toCertG_bound _ (fun hD ↦ absurd hD (leanVmSpec_D_nil O H F bytecode)) h
  · change (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ cap
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

end Program

end MldsaGkr.Security128.Outer
