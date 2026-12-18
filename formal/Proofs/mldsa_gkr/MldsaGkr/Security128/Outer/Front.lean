/- Adapted from leanVM, Protocol/EndToEnd/{Front/Spec,Sound/Assemble,Sound/Theorem}.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Prices

namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound (RetOK retOK_busTable retOK_publicInputPhase)
open scoped ENNReal NNReal

set_option maxHeartbeats 2000000

theorem cap_lt_one : cap < 1 := cap_msg.trans_lt εmsg_lt_one

theorem oodError_le {L μ : ℕ} (hL : L ≤ 2 ^ 12) (hμ : μ ≤ Whir.maxLogStack) :
    oodError L μ ≤ cap := by
  rw [oodError]
  refine div_le ?_
  calc L.choose 2 * μ ≤ L ^ 2 * Whir.maxLogStack := Nat.mul_le_mul (Nat.choose_le_pow L 2) hμ
    _ ≤ (2 ^ 12) ^ 2 * Whir.maxLogStack := by gcongr
    _ ≤ 15959808721184167654 := by simp only [Whir.maxLogStack]; norm_num

section Errors

variable {prog : LeanIsaProgram} {s : Sizes} {L : ℕ}

theorem le_cap {x : ℝ≥0∞} {N : ℕ} (hx : x = (N : ℝ≥0∞) / Fintype.card E) (hN : N ≤ 15959808721184167654) :
    x ≤ cap :=
  hx ▸ div_le hN

/-- **The front phases' errors on at most `L ≤ 2^12` candidates**, each within `cap`; the
largest, the fingerprint challenges', is `L · 2^μ_bus / |E| ≤ 2^53/|E|`. -/
theorem frontErrors (hs : s.Admissible prog) (hL : L ≤ 2 ^ 12) :
    abError (leanIsaInstance prog s) L < 1 ∧ abError (leanIsaInstance prog s) L + 0 ≤ cap ∧
    roundError L 4 ≤ cap ∧ interpLead L 2 (lambdaError L) ≤ cap ∧
    lambdaError L + 0 ≤ cap ∧ roundError 1 2 + 0 ≤ cap ∧ roundError L 3 ≤ cap ∧
    pubLead L ≤ cap ∧
    xiError (leanIsaInstance prog s) L + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) (pubLead L) ≤
        cap ∧
    (L : ℝ≥0∞) * KeccakGkr.errE 92 ≤ cap ∧ (L : ℝ≥0∞) * KeccakGkr.errE 3 ≤ cap ∧
    (L : ℝ≥0∞) * KeccakGkr.errE 2 + (L : ℝ≥0∞) * KeccakGkr.errE 2 ≤ cap := by
  have hab : abError (leanIsaInstance prog s) L =
      ((L * 2 ^ (leanIsaInstance prog s).μBus : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [abError, coe_overE_E, mul_div_card]
  have hμ : L * 2 ^ (leanIsaInstance prog s).μBus ≤ 15959808721184167654 :=
    (Nat.mul_le_mul hL (Nat.pow_le_pow_right (by norm_num) (μBus_le_of_admissible hs))).trans
      (by norm_num)
  have habε : abError (leanIsaInstance prog s) L ≤ cap := le_cap hab hμ
  refine ⟨habε.trans_lt cap_lt_one, by rwa [add_zero], le_cap (roundError_eq L 4) (by omega),
    ?_, ?_, ?_, le_cap (roundError_eq L 3) (by omega), le_cap (pubLead_eq L) (by omega), ?_,
    le_cap (errE_eq L 92) (by omega), le_cap (errE_eq L 3) (by omega), ?_⟩
  · rw [interpLead_eq, Nat.cast_two, unitError_eq, lambdaError_eq, ← Nat.cast_two,
      mul_div_card, div_card_add]
    exact le_cap rfl (by omega)
  · rw [add_zero]; exact le_cap (lambdaError_eq L) (by omega)
  · rw [add_zero]; exact le_cap (roundError_eq 1 2) (by norm_num)
  · have hn : (verifierLayout prog s).tableLogHeights.foldl max 0 ≠ 0 := by
      rw [rounds_leanIsa prog s (fl := some (keccakRegion prog s))]
      show (leanIsaInstance prog s).τmax ≠ 0
      have : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
        (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
      have h9 := s.minSteps_le
      simp only [keccakMinStepsLog] at h9
      omega
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hn', List.replicate_succ]
    simp only [sumcheckLead]
    rw [add_zero, xiError, coe_div_natCard_E, mul_div_card,
      show (leanIsaInstance prog s).B = 2 from sumcheckB_leanIsa prog s]
    exact le_cap rfl (by omega)
  · rw [errE_eq, div_card_add]; exact le_cap rfl (by omega)

end Errors

/-! ## The composition -/

section Front

variable {prog : LeanIsaProgram} (input : PublicInput) {s : Sizes}
  {S : Set (Column (verifierLayout prog s).stackLog)} {L : ℕ}

-- The table returns at most 209 claims and the public input adds at most three.
private noncomputable def keccakFromTable (hs : s.Admissible prog) (hSL : S.ncard ≤ L) (hL : L ≤ 2 ^ 12)
    {T : ℝ≥0∞} (hT : T ≤ cap) (claims : List Verifier.ColumnClaim) (hcl : claims.length ≤ 212) :
    Spec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre prog s (CS prog s S) claims)
      (FrontPost prog s S) cap (keccakLead L) T :=
  have he := frontErrors (prog := prog) (s := s) hs hL
  (Sound.Spec.retInv (keccakPhaseSpec prog s (CS prog s S) (fun _ _ _ ↦ rfl) (L₀ := L) (fun _ ↦ hSL) hT
      he.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.2 claims)
    (fun r ↦ r.1.length ≤ claims.length) (retOK_keccakPhase _ claims)).mono (fun _ h ↦ h)
    (fun r h ⟨⟨⟨hpl, hsl⟩, hD⟩, hlen⟩ ↦ by
      refine ⟨hpl, hsl, by simp only [maxStackedClaims]; omega, fun q hq hG ↦ hD q hq ⟨hG.1, ?_⟩⟩
      refine ⟨hpl, hsl, fun i hi ↦ ?_⟩
      have := (hG.2 ⟨i, hi⟩).symm
      rw [qkOf_eq_qkAt, placement_qkeccak]
      exact this)
    le_rfl le_rfl le_rfl

/-- **The Keccak phase, to `FrontPost`**, for at most `203` claims, its slices followed by a group
of lead `T`. -/
noncomputable def keccakPart (hs : s.Admissible prog) (hSL : S.ncard ≤ L) (hL : L ≤ 2 ^ 12)
    {T : ℝ≥0∞} (hT : T ≤ cap) (claims : List Verifier.ColumnClaim) (hcl : claims.length ≤ 203) :
    Spec (keccakPhaseClaims (verifierLayout prog s) claims) (KeccakPre prog s (CS prog s S) claims)
      (FrontPost prog s S) cap (keccakLead L) T :=
  keccakFromTable hs hSL hL hT claims (by omega)

open Classical in
/-- **The public input, then the Keccak phase**, after at most `209` claims of the table phase,
holding the virtual claims at the low coordinates of the point `pt`: the public challenge, then
the Keccak phase's batching and segment challenges, one group of lead `pubLead L`. -/
private noncomputable def publicFromTable (hs : s.Admissible prog) (hSL : S.ncard ≤ L) (hL : L ≤ 2 ^ 12)
    {T : ℝ≥0∞} (hT : T ≤ cap) (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 209)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    Spec ((Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind
        fun pc ↦ keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (FrontPost prog s S) cap (pubLead L) T :=
  if hv : VirtAt s cl pt.toList then
    ((Sound.Spec.retInv (pubPhaseSpec prog s (verifierLayout prog s) (CS prog s S) (toI prog s)
        (WireHolds prog s) cl input pt (pubLayoutHyp_verifierLayout prog s)
        (digestHalves_publicInputDigest input) (fun _ _ _ ↦ rfl) (L₀ := L) (fun _ ↦ hSL)
        (εmax := cap) (T := keccakLead L))
      _ (pub_not_virtual _ _)).mono
      (Pre' := fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
      if hpc : pc.length ≤ 3 ∧ ∀ c ∈ pc, c.column ∉ keccakVirtualColumns then
        (keccakFromTable hs hSL hL hT (cl ++ pc) (by rw [List.length_append]; have := hpc.1; omega)).mono
          (fun _ hp ↦ keccakPre_of prog s (CS prog s S) (by simp)
            (fun j hj ↦ (hv j hj).imp fun _ h ↦ List.mem_append_left _ h) hp.1)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hpc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hv hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The public input, then the Keccak phase**, after at most `200` claims of the table phase,
holding the virtual claims at the low coordinates of the point `pt`: the public challenge, then
the Keccak phase's batching and segment challenges, one group of lead `pubLead L`. -/
noncomputable def pubPart (hs : s.Admissible prog) (hSL : S.ncard ≤ L) (hL : L ≤ 2 ^ 12)
    {T : ℝ≥0∞} (hT : T ≤ cap) (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 200)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    Spec ((Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)).bind
        fun pc ↦ keccakPhaseClaims (verifierLayout prog s) (cl ++ pc))
      (fun h ↦ VirtAt s cl pt.toList ∧
        PubPre prog s (verifierLayout prog s) (CS prog s S) (toI prog s) (WireHolds prog s) cl
          input pt h)
      (FrontPost prog s S) cap (pubLead L) T :=
  publicFromTable input hs hSL hL hT cl (by omega) pt

open Classical in
/-- **The front phases**, from the commitment condition on a finite set `S` of at most `L ≤ 2^12`
candidates to `FrontPost`, their last move followed by a group of lead `T ≤ cap` (ring
switching's with the opening's `λ`). The lead is the fingerprint challenges', within
`cap`. -/
noncomputable def frontSpecAt (hs : s.Admissible prog) (hS : S.Finite) (hSL : S.ncard ≤ L)
    (hL : L ≤ 2 ^ 12) {T : ℝ≥0∞} (hT : T ≤ cap) :
    Spec (frontProg computedBytecodeValue (verifierLayout prog s) (publicInputDigest input))
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (FrontPost prog s S) cap cap T :=
  have he := frontErrors (prog := prog) (s := s) hs hL
  Spec.congr (by simp only [frontProg, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]) <|
    ((Sound.Spec.retInv (busTableSpec_leanIsa prog s input (fl := some (keccakRegion prog s))
        (candsS prog s S) (candsS_finite hS) (candsS_ncard hS hSL) he.1 he.2.2.1
        he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1
        he.2.2.2.2.2.2.2.2.1)
      (fun cl ↦ cl.length ≤ 209) (fun l a h ↦ retOK_busTable _ _ l a h)).mono
      (Pre' := fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (fun _ hp ↦ by
        obtain ⟨⟨W, hW⟩, hd⟩ := hp
        exact ⟨W, hW, by rintro _ ⟨q, hq, rfl⟩ hin; exact hd q hq hin⟩)
      (fun _ _ h ↦ h) le_rfl he.2.1 le_rfl).bind' fun cl ↦
    if hcl : cl.length ≤ 209 then
      (Spec.exPre fun pt ↦ publicFromTable input hs hSL hL hT cl hcl pt).mono
        (fun h hp ↦ tablePost_pubPre prog s (candsS prog s S) input (CS prog s S)
          (fun _ q hq _ _ ↦ ⟨q, hq, rfl⟩) cl h hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hcl hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Front

structure FrontIface (ev : List K → List E → E → VerifierProgram Unit) (prog : LeanIsaProgram)
    (input : PublicInput) (publicInput : Digest256) : Type where
  frontSpec : ∀ (s : Sizes) (ρ : ℕ), s.Admissible prog →
    Whir.Admissible (verifierLayout prog s).stackLog ρ →
    ∀ (S : Set (Column (verifierLayout prog s).stackLog)), S.Finite → S.ncard ≤ 2 ^ 12 →
    ∀ {T : ℝ≥0∞}, T ≤ cap →
    Spec (frontProg ev (verifierLayout prog s) publicInput)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (FrontPost prog s S) cap cap T

noncomputable def frontIface (prog : LeanIsaProgram) (input : PublicInput) :
    FrontIface computedBytecodeValue prog input (publicInputDigest input) where
  frontSpec _ _ hs _ _ hS hSL _ hT := frontSpecAt input hs hS hSL le_rfl hT

end MldsaGkr.Security128.Outer
