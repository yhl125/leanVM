/- Adapted from leanVM, Protocol/EndToEnd/Sound/{Theorem,Statements}.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Assembly
import LeanVM.Protocol.EndToEnd.Sound.Statements

namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
set_option maxHeartbeats 1000000

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

/- The enumeration of `Digest256` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

section
variable (O : OpeningIface) (H : Strong O) (prog : LeanIsaProgram) (input : PublicInput)

/-- The statement's verifier uses `leanVmCert` with the front phases supplied.
If it accepts when the certificate predicate `D` holds, the run is good. -/
noncomputable abbrev stmtCert :
    CertG (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (stmtG O prog input) :=
  leanVmCert O H (frontIface prog input) (bytecodeWords prog)

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `cap`. -/
theorem stmtCert_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (stmtCert O H prog input).ε h ≤ cap :=
  leanVmCert_bound O H (frontIface prog input) (bytecodeWords prog) h

theorem realSpec_D {s : Sizes} {ρ : ℕ} (hs : s.Admissible prog)
    (hadm : Whir.Admissible (μs prog s) ρ) {h₀ : List Ev} {e : Ev}
    (hce : (commitStack (μs prog s) ρ (verifierLayout prog s).stackLanes).after [e] =
      some (.ret ()))
    (hpost : RootDoom O prog s ρ (commits (h₀ ++ [e]))) :
    (realSpec O H (frontIface prog input) moves_computedBytecodeValue hs hadm).D h₀ [e] := by
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ ?_, Spec.start_D _ _ hpost⟩
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  exact (commitSpec_D _ _ hc h₀ e).2 hpost

/-- The root predicate implies the certificate predicate `D` along a history where
`readAnnouncedSizes` returned the layout of admissible sizes `s` and the root was committed by `e`,
provided the commitments have the shape required at level zero. -/
theorem leanVmSpec_D_commit {l₁ : List Ev} {s : Sizes} {ρ : ℕ}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ =
      some (.ret (verifierLayout prog s, ρ)))
    (hg : Good prog (verifierLayout prog s, ρ) s) {e : Ev}
    (hce : (commitStack (μs prog s) ρ (verifierLayout prog s).stackLanes).after [e] =
      some (.ret ()))
    (hpost : RootDoom O prog s ρ (commits (l₁ ++ [e]))) :
    (leanVmSpec O H (frontIface prog input) (bytecodeWords prog)).D [] (l₁ ++ [e]) := by
  -- After the root, the ghost body takes an out-of-domain sample and cannot return immediately.
  set pd := publicInputDigest input
  have hbody : ∀ {γ : Type} (g : Whir.Sound.WhirTrace → VerifierProgram γ),
      ∃ q, ((veBodyG computedBytecodeValue pd (verifierLayout prog s) ρ).bind g).after [e] =
        some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    simp only [veBodyG, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
    rw [show [e] = [e] ++ [] from rfl, VerifierProgram.after_bind_append _ hce]
    have hnil : ∀ {δ : Type} (p : VerifierProgram δ), p.after [] = some p := fun p ↦ by
      cases p <;> rfl
    refine ⟨_, hnil _, fun c hc ↦ ?_⟩
    obtain ⟨a, ha, -⟩ := bind_eq_ret_iff hc
    exact readOod_ne_ret (μs_ne_zero (s := s) (by rw [μs, ← hg.1]; exact hg.2.2)) a ha
  have hveG : ∀ {γ : Type} (g : (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace → VerifierProgram γ),
      ∃ q, ((verifyExecutionClaimsG computedBytecodeValue (bytecodeWords prog) pd).bind g).after
        (l₁ ++ [e]) = some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    obtain ⟨q, hq, hne⟩ := hbody (γ := γ) fun tr ↦ g ((verifierLayout prog s, ρ), tr)
    refine ⟨q, ?_, hne⟩
    simp only [verifyExecutionClaimsG, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
    rw [VerifierProgram.after_bind_append _ hl₁]
    exact hq
  obtain ⟨q₀, hq₀, hne₀⟩ := hveG (γ := Bool × (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)
    fun d ↦ VerifierProgram.ret (true, d)
  have hs₀ := retSplit_eq_none_of_after hq₀ hne₀
  obtain ⟨q₁, hq₁, hne₁⟩ := hveG (γ := (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)
    VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₁
  have hs₁ := retSplit_eq_none_of_after hq₁ hne₁
  obtain ⟨q₂, hq₂, hne₂⟩ := hbody (γ := Whir.Sound.WhirTrace) VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₂
  have hs₂ := retSplit_eq_none_of_after hq₂ hne₂
  rw [leanVmSpec]
  erw [Spec.congr_D, Spec.bindNeverRet_D, Spec.congr_D]
  refine Or.inl ((Spec.bindD_none hs₀).2 ⟨?_, rfl⟩)
  refine (Spec.bindD_none hs₁).2 ?_
  rw [veSpec]
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ l₁ [e] hl₁)
    (List.cons_ne_nil _ _)).2 ?_
  apply (Spec.bindD_none hs₂).2
  have hex : AdmAt prog (verifierLayout prog s, ρ) := ⟨s, rfl, hg.2.1, hg.2.2⟩
  have hs' : hex.choose = s := verifierLayout_injective prog hex.choose_spec.1.symm
  rw [bodySpec_D O H (frontIface prog input) moves_computedBytecodeValue _ hex]
  refine realSpec_D O H prog input _ _ ?_ ?_
  · rw [hs']; exact hce
  · rw [hs', List.nil_append]; exact hpost

/-- For an accepted proof, the prefix of the extracted history through the stack's root
ends at a boundary where the certificate predicate `D` holds. -/
theorem doomedRun_of_verify {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true) :
    DoomedRun (stmtCert O H prog input) (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      π c := by
  set hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
    (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π with hhist
  obtain ⟨hafter, hws⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  rw [← hhist] at hafter hws
  -- The ghost's run: the announced sizes, the root, the rest.
  obtain ⟨u, m, m', hm, hve, -⟩ := after_bind_ret (leanVmProgramG_ret hafter)
  rw [leanVmProgramG] at hve
  obtain ⟨d, m₁, m₂, rfl, hve, -⟩ := after_bind_ret hve
  rw [verifyExecutionClaimsG] at hve
  obtain ⟨a, l₁, r, rfl, hl₁, hbody⟩ := after_bind_ret hve
  obtain ⟨tr, r₀, r₃, rfl, hbody, -⟩ := after_bind_ret hbody
  obtain ⟨lay, ρ⟩ := a
  obtain ⟨s, hg, hreads⟩ := good_of_readSizes hl₁
  obtain ⟨hlay, hs, hadm⟩ := hg
  simp only at hlay hadm
  subst hlay
  simp only [veBodyG, VerifierProgram.bind_eq] at hbody
  obtain ⟨v, r₁, r₂, rfl, hce, -⟩ := after_bind_ret hbody
  obtain ⟨level, rest, W', -, rfl⟩ := commitStack_after_ret hce
  set e := Ev.commit (levelHeight (verifierLayout prog s).stackLog level)
    (2 ^ level.fold) W' with he
  have hce' : (commitStack (μs prog s) ρ (verifierLayout prog s).stackLanes).after [e] =
      some (.ret ()) := by cases v; exact hce
  have hpre : l₁ ++ [e] <+: hist := by
    rw [hm]
    exact ⟨r₂ ++ r₃ ++ m₂ ++ m', by simp⟩
  -- The root's shape and word.
  have hcomm : commits (l₁ ++ [e]) = commits [e] := by
    rw [Compile.commits_append, hreads, commits_map_read, List.nil_append]
  have hwell : ∀ ht w W, e = Ev.commit ht w W → WellShaped w W := by
    intro ht w W hw
    refine hws ht w W ?_
    rw [hm, ← hw]
    simp
  have hshape : O.ShapeOK₀ (μs prog s) ρ (commits (l₁ ++ [e])) := by
    rw [hcomm]; exact O.shape_commitStack hadm hwell hce'
  have hdoom : RootDoom O prog s ρ (commits (l₁ ++ [e])) :=
    ⟨hshape, O.word₀ (commits (l₁ ++ [e])), O.shape_word hshape⟩
  exact ⟨l₁ ++ [e], hpre, by rw [he]; exact boundary_append_commit _ _ _ _,
    leanVmSpec_D_commit O H prog input hl₁ ⟨rfl, hs, hadm⟩ hce' hdoom⟩

end

variable (O : OpeningIface) (H : Strong O)

/-- A statement's root prefixes the history and its certificate predicate `D` holds on the suffix. -/
def anyD (h : List Ev) : Prop :=
  ∃ x, stmtHistory x <+: h ∧ (stmtCert O H x.1 x.2).D (h.drop (stmtHistory x).length)

open Classical in
/-- The escape bound for every statement: its certificate's past its root, `0` elsewhere. -/
noncomputable def anyε (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x, stmtHistory x <+: h then
    (stmtCert O H hx.choose.1 hx.choose.2).ε (h.drop (stmtHistory hx.choose).length)
  else 0

theorem anyD_iff (x : Statement) (h' : List Ev) :
    anyD O H (stmtHistory x ++ h') ↔ (stmtCert O H x.1 x.2).D h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := stmt_eq_of_prefix hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

theorem anyε_eq (x : Statement) (h' : List Ev) :
    anyε O H (stmtHistory x ++ h') = (stmtCert O H x.1 x.2).ε h' := by
  unfold anyε
  split
  · rename_i hx
    rw [stmt_eq_of_prefix hx.choose_spec (List.prefix_append _ _)]
    simp
  · rename_i hx
    exact absurd ⟨x, List.prefix_append _ _⟩ hx

/-- A doomed history is past a root. -/
theorem anyD_split {h : List Ev} (hD : anyD O H h) :
    ∃ x h', h = stmtHistory x ++ h' ∧ (stmtCert O H x.1 x.2).D h' := by
  obtain ⟨x, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', rfl, by simpa using hD⟩

/-- **The certificate of every statement.** -/
noncomputable def anyCert : CertG anyProgram (anyG O) where
  D := anyD O H
  ε := anyε O H
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split O H hD
    have hax := after_stmtHistory x
    rw [List.append_assoc, anyD_iff]
    exact (stmtCert O H x.1 x.2).read e
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split O H hD
    have hax := after_stmtHistory x
    rw [List.append_assoc, anyD_iff]
    exact (stmtCert O H x.1 x.2).grind
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w r k word hr ha hw hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split O H hD
    have hax := after_stmtHistory x
    rw [List.append_assoc, anyD_iff]
    exact (stmtCert O H x.1 x.2).commit word
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h p hr hb ha hp hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split O H hD
    have hax := after_stmtHistory x
    rw [esc_drop (h₀ := stmtHistory x) (commits_stmtHistory x) (anyD_iff O H x), anyε_eq]
    exact (stmtCert O H x.1 x.2).group (reachable_drop hax (commits_stmtHistory x) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hp hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split O H hD
    have hax := after_stmtHistory x
    exact ⟨x, h', rfl, (stmtCert O H x.1 x.2).final
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx⟩

theorem anyCert_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (anyCert O H).ε h ≤ cap := by
  by_cases hx : ∃ x, stmtHistory x <+: h
  · obtain ⟨x, h', rfl⟩ : ∃ x h', h = stmtHistory x ++ h' := by
      obtain ⟨x, h', he⟩ := hx
      exact ⟨x, h', he.symm⟩
    show _ * anyε O H _ ≤ _
    rw [anyε_eq, grindBits_stmt]
    exact stmtCert_bound O H x.1 x.2 h'
  · show _ * anyε O H _ ≤ _
    simp only [anyε, hx, ↓reduceDIte, mul_zero, zero_le]

theorem doomed_of_doomedRun {x : Statement} {π : Proof} {c : KeccakCalls.QueryCache}
    (hv : Rom.verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2))
      (leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)) π = some true)
    (hd : DoomedRun (stmtCert O H x.1 x.2) (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2)) π
      c) :
    Doomed (anyCert O H) leanVmSeeds (x, π) c := by
  obtain ⟨h₀, hh₀, hb, hD⟩ := hd
  refine ⟨stmtHistory x ++ h₀, ?_,
    by show (stmtHistory x).length ≤ _; rw [List.length_append]; omega, ?_,
    (anyD_iff O H x h₀).mpr hD⟩
  · change stmtHistory x ++ h₀ <+: extractedFrom (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t))
      (leanVmSeed (bytecodeWords x.1) (publicInputDigest x.2)) (nodeAt anyProgram (stmtHistory x))
      (stmtHistory x) π
    rw [nodeAt_stmtHistory, extractedFrom_eq _ _ _ _ _ _ hv]
    exact (List.prefix_append_right_inj _).mpr hh₀
  · rcases List.eq_nil_or_concat h₀ with rfl | ⟨h'', e, rfl⟩
    · rw [List.append_nil]; exact (rootOk_stmtHistory x).2.1
    · rw [List.concat_eq_append] at hb ⊢
      rw [← List.append_assoc]
      exact boundary_append_of hb

end MldsaGkr.Security128.Outer
