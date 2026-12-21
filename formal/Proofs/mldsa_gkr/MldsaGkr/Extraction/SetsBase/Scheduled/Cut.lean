import MldsaGkr.Extraction.SetsBase.Cut
import MldsaGkr.WhirExt.Sets.Opening

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Profiles (layout suffixSchedule)
open Verifier.Sets (DepthOK)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open MldsaGkr.Verifier

variable (p : Params) (hp : Wide p)
variable {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}

def innerProgramCut (n : Nat) (x : Digest) : VerifierProgram (Bool × WhirTrace) :=
  (VerifierProgram.require (Verifier.Sets.validCount (variant p hp) n)).bind fun _ =>
  (Soundness.SetsRom.front p hp n x).bind fun cs =>
    (WhirExt.verifyStackedOpeningCutS (suffixSchedule (variant p hp) (depth n)) cs).bind
      fun tr => .ret (true,tr)

def skFront (d : Nat) : List Sound.Op :=
  List.replicate 4 .read ++
    WhirExt.skCommitStackS (suffixSchedule (variant p hp) d) (layout (variant p hp)).live ++
    (Verifier.Sets.reduceOps (variant p hp) d).map opOf

def skInner (d : Nat) : List Sound.Op :=
  skFront p hp d ++ ([.sample] ++ WhirExt.skWhirS (suffixSchedule (variant p hp) d))

def mOff (d : Nat) : Nat := (skFront p hp d).length + 1

theorem plain_reduceOps {d : Nat} (ok : DepthOK (variant p hp) d) :
    ∀ op ∈ Verifier.Sets.reduceOps (variant p hp) d, (∀ h w, op ≠ .commit h w) ∧ op ≠ .query := by
  let plain : Verifier.Op → Bool
    | .commit .. | .query => false
    | _ => true
  have all := Proof.Rom.Sets.reductions_all p hp ok plain rfl rfl
  intro op mem
  have := List.all_eq_true.mp all op mem
  cases op <;> simp_all [plain]

theorem skel_frontClaims (n : Nat) (ok : DepthOK (variant p hp) (depth n)) (x : Digest) :
    SkelP (Soundness.SetsRom.front p hp n x) (skFront p hp (depth n)) fun _ => True := by
  have shape : SkelP (shapeFrag n (depth n)) (List.replicate 4 .read) fun _ => True := by
    delta shapeFrag
    exact ((skel_readScalars 4).bind fun xs _ =>
      (skel_require (xs = [eOfNat n, eOfNat (depth n), 1, 1])).weaken).mono
        (List.append_nil _) fun _ _ => trivial
  delta Soundness.SetsRom.front Verifier.Sets.front skFront
  rw [List.append_assoc]
  exact shape.bind fun _ _ => (WhirExt.Sets.skel_root p hp ok).bind fun _ _ =>
    skelP_of_fits (Verifier.Sets.reductionsFit _ n _ ok.1 x) (plain_reduceOps p hp ok)

theorem xcut_inner (n : Nat) (x : Digest) :
    XCut H F (Soundness.SetsRom.programG p hp n x) (innerProgramCut p hp n x) := by
  by_cases tag : Verifier.Sets.validCount (variant p hp) n
  · rw [Soundness.SetsRom.program_trace p hp tag]
    delta innerProgramCut VerifierProgram.require
    rw [ite_eq_left tag, VerifierProgram.ret_bind]
    exact XCut.bind _ fun cs _ =>
      (WhirExt.Sets.xcut_verifyStackedOpeningG p hp (depth n) cs).mapRet fun tr => (true,tr)
  · delta Soundness.SetsRom.programG Verifier.Sets.programG Verifier.Sets.dispatch Verifier.Sets.preflight
    rw [ite_eq_right tag]
    intro s h a s' hist hx
    cases hx

theorem rowsFit_innerCut (n : Nat) (ok : DepthOK (variant p hp) (depth n)) (x : Digest) :
    RowsFit (innerProgramCut p hp n x) := by
  apply Rows.rowsFit (Q := fun _ => True)
  refine Rows.bind (Moves.require _).rows fun _ _ =>
    Rows.bind (p := Soundness.SetsRom.front p hp n x) (Q := fun _ => True) ?_ fun cs _ =>
      Rows.bind (WhirExt.rows_verifyStackedOpeningCut _ cs) fun _ _ => Rows.ret trivial
  exact Rows.bind (shapeMoves 64 n (depth n)).rows fun _ _ =>
    Rows.bind (Profiles.commitment_rows (variant p hp) ok.1 (depth_le ok) []).1 fun _ _ =>
      Verifier.Sets.reduced_rows _ n _ ok x

theorem skel_innerCut (n : Nat) (ok : DepthOK (variant p hp) (depth n)) (x : Digest) :
    SkelP (innerProgramCut p hp n x) (skInner p hp (depth n)) fun _ => True := by
  exact ((skel_require _).bind fun _ _ => (skel_frontClaims p hp n ok x).bind fun cs _ =>
    (WhirExt.skel_verifyStackedOpeningCut _ cs).bind fun _ _ => SkelP.ret trivial).mono
      (by simp [skInner]) fun _ h => h

theorem dec_innerCut (n : Nat) (ok : DepthOK (variant p hp) (depth n)) (x : Digest) :
    DecP (innerProgramCut p hp n x) Prod.snd fun h =>
      WhirExt.decWhirCutS (suffixSchedule (variant p hp) (depth n)) (h.drop (mOff p hp (depth n))) := by
  refine DecP.congr (DecP.drop (skel_require _) fun _ _ =>
    DecP.drop (skel_frontClaims p hp n ok x) fun cs _ =>
    DecP.mapRet (WhirExt.dec_verifyStackedOpeningCut _ cs) (fun tr => (true,tr)) Prod.snd
      (fun _ => rfl)) ?_
  intro hist
  simp only [List.length_nil, List.drop_zero, List.drop_drop, mOff, Nat.add_comm]

theorem xrun_innerProgramG {n : Nat} {x : Digest} {s s' : VerifierProgramState} {h hist : List Ev}
    (hx : xrun H F (Soundness.SetsRom.program p hp n x) s h = some (true, s', hist)) :
    ∃ tr, xrun H F (Soundness.SetsRom.programG p hp n x) s h = some ((true, tr), s', hist) := by
  rw [← Soundness.SetsRom.program_eq_verifier p hp, xrun_bind] at hx
  obtain ⟨⟨⟨b,tr⟩,s₁,h₁⟩, hr, hf⟩ := Option.bind_eq_some_iff.mp hx
  simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl,rfl,rfl⟩ := hf
  exact ⟨tr, hr⟩

theorem replayU_innerCut {F' : KeccakState → Option KeccakState} {n : Nat}
    (ok : DepthOK (variant p hp) (depth n)) {x : Digest}
    {s : VerifierProgramState} {h : List Ev} {a : Bool × WhirTrace} {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (Soundness.SetsRom.programG p hp n x) s h = some (a, s', hist))
    (hR : RootsInv H s.roots h)
    (hF : ∀ y ∈ replayIn F (innerProgramCut p hp n x) s, F' y = F y) :
    ∃ s₁ h₁, xrun H F (innerProgramCut p hp n x) s h = some (a, s₁, h₁) ∧
      replayU F' (innerProgramCut p hp n x) s = some (a, { s₁ with read := s.read }) ∧
      RootsInv H s₁.roots hist := by
  obtain ⟨s₁, h₁, hc, l, rfl, hl⟩ := xcut_inner p hp n x s h a s' hist hx
  have hR₁ := xrun_rootsInv H F _ _ _ (rowsFit_innerCut p hp n ok x) hR hc
  refine ⟨s₁, h₁, hc, ?_, ?_, hR₁.fit⟩
  · rw [replayU_congr _ _ hF]
    exact replayU_of_xrun H F _ _ _ hc
  · rw [commits_append, hl, List.append_nil]
    exact hR₁.commits_eq

theorem replayU_innerCut_split {n : Nat} (ok : DepthOK (variant p hp) (depth n)) {x : Digest}
    {s s' : VerifierProgramState} {tr : WhirTrace}
    (hrep : replayU F (innerProgramCut p hp n x) s = some ((true, tr), s')) :
    ∃ hR, skelReplay F (skInner p hp (depth n)) [] s = some (hR, s') ∧
      WhirExt.decWhirCutS (suffixSchedule (variant p hp) (depth n)) (hR.drop (mOff p hp (depth n))) = some tr := by
  obtain ⟨hist, ha, hsk⟩ := skelReplay_of_replayU F _ s [] hrep
  exact ⟨hist, hsk _ ((skel_innerCut p hp n ok x).1 [] hist _ ha), dec_innerCut p hp n ok x hist _ ha⟩

end MldsaGkr.Extraction.SetsBase.Scheduled
