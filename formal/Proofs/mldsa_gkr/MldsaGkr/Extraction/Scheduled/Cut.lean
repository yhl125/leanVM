import MldsaGkr.Extraction.Cut
import MldsaGkr.WhirExt

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

variable {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}

def innerProgramCut (n : ℕ) (d : Digest) : VerifierProgram (Bool × WhirTrace) :=
  (front n (generated (depth n)) d).bind fun cs ↦
    (WhirExt.verifyStackedOpeningCutS (generated (depth n)) cs).bind fun tr ↦ .ret (true, tr)

def skFront (p : ℕ) : List Sound.Op :=
  List.replicate 4 .read ++ WhirExt.skCommitStackS (generated p) (rootRowWords 6) ++ (reduceOps p).map opOf

def skInner (p : ℕ) : List Sound.Op := skFront p ++ ([.sample] ++ WhirExt.skWhirS (generated p))

def mOff (p : ℕ) : ℕ := (skFront p).length + 1

theorem plain_reduceOps {p : ℕ} (hi : p ≤ 53) :
    ∀ op ∈ reduceOps p, (∀ h w, op ≠ .commit h w) ∧ op ≠ .query := by
  let plain : Verifier.Op → Bool
    | .commit .. | .query => false
    | _ => true
  have hp := reductions_all p hi plain rfl rfl (fun _ _ ↦ rfl)
  intro op mem
  have := List.all_eq_true.mp hp op mem
  cases op <;> simp_all [plain]

theorem skel_frontClaims (n : ℕ) (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) (d : Digest) :
    SkelP (front n (generated (depth n)) d) (skFront (depth n)) fun _ ↦ True := by
  have shape : SkelP (shapeFrag n (depth n)) (List.replicate 4 .read) fun _ ↦ True := by
    unfold shapeFrag
    exact ((skel_readScalars 4).bind fun xs _ ↦ (skel_require (xs = [eOfNat n, eOfNat (depth n), 1, 1])).weaken).mono (List.append_nil _) fun _ _ ↦ trivial
  unfold front skFront
  simpa only [VerifierProgram.bind_eq, List.nil_append, List.append_assoc] using
    ((skel_require (validCount n)).bind fun _ _ ↦ shape.bind fun _ _ ↦
      (WhirExt.skel_root hs).bind fun _ _ ↦
        skelP_of_fits (reductionsFit n (depth n) lo d) (plain_reduceOps (hi.trans (by decide))))

theorem xcut_inner (n : ℕ) (d : Digest) : XCut H F (programG n (generated (depth n)) d) (innerProgramCut n d) :=
  XCut.bind _ fun cs _ ↦ (WhirExt.xcut_verifyStackedOpeningG (generated (depth n)) cs).mapRet fun tr ↦ (true, tr)

attribute [local irreducible] Rows Moves in
theorem rowsFit_innerCut (n : ℕ) (hp : depth n ≤ 24) (d : Digest) : RowsFit (innerProgramCut n d) := by
  apply Rows.rowsFit (Q := fun _ => True)
  refine Rows.bind (p := front n (generated (depth n)) d) (Q := fun _ => True) ?_ fun cs _ =>
    Rows.bind (WhirExt.rows_verifyStackedOpeningCut (generated (depth n)) cs) fun _ _ => Rows.ret trivial
  unfold front
  exact Rows.bind (Moves.require _).rows fun _ _ =>
    Rows.bind (shapeMoves 64 n (depth n)).rows fun _ _ =>
      Rows.bind (root_rows (generated (depth n))) fun _ _ => reduced_rows n _ hp d

theorem skel_innerCut (n : ℕ) (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) (d : Digest) :
    SkelP (innerProgramCut n d) (skInner (depth n)) fun _ ↦ True := by
  exact ((skel_frontClaims n lo hi hs d).bind fun cs _ ↦
    (WhirExt.skel_verifyStackedOpeningCut (generated (depth n)) cs).bind fun _ _ ↦ SkelP.ret trivial).mono
      (by simp [skInner]) fun _ h ↦ h

theorem dec_innerCut (n : ℕ) (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) (d : Digest) :
    DecP (innerProgramCut n d) Prod.snd fun h ↦ WhirExt.decWhirCutS (generated (depth n)) (h.drop (mOff (depth n))) := by
  refine DecP.congr (DecP.drop (skel_frontClaims n lo hi hs d) fun cs _ ↦
    DecP.mapRet (WhirExt.dec_verifyStackedOpeningCut (generated (depth n)) cs) (fun tr ↦ (true, tr)) Prod.snd
      (fun _ ↦ rfl)) ?_
  intro hist
  simp only [List.drop_drop, mOff, Nat.add_comm]

theorem xrun_innerProgramG {n : ℕ} {d : Digest} {s s' : VerifierProgramState} {h hist : List Ev}
    (hx : xrun H F (MldsaGkr.program n (generated (depth n)) d) s h = some (true, s', hist)) :
    ∃ tr, xrun H F (programG n (generated (depth n)) d) s h = some ((true, tr), s', hist) := by
  rw [MldsaGkr.program, xrun_bind] at hx
  obtain ⟨⟨⟨b,tr⟩,s₁,h₁⟩, hr, hf⟩ := Option.bind_eq_some_iff.mp hx
  simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl,rfl,rfl⟩ := hf
  exact ⟨tr, hr⟩

theorem replayU_innerCut {F' : KeccakState → Option KeccakState} {n : ℕ} (hp : depth n ≤ 24) {d : Digest}
    {s : VerifierProgramState} {h : List Ev} {a : Bool × WhirTrace} {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (programG n (generated (depth n)) d) s h = some (a, s', hist))
    (hR : RootsInv H s.roots h)
    (hF : ∀ x ∈ replayIn F (innerProgramCut n d) s, F' x = F x) :
    ∃ s₁ h₁, xrun H F (innerProgramCut n d) s h = some (a, s₁, h₁) ∧
      replayU F' (innerProgramCut n d) s = some (a, { s₁ with read := s.read }) ∧
      RootsInv H s₁.roots hist := by
  obtain ⟨s₁, h₁, hc, l, rfl, hl⟩ := xcut_inner n d s h a s' hist hx
  have hR₁ := xrun_rootsInv H F _ _ _ (rowsFit_innerCut n hp d) hR hc
  refine ⟨s₁, h₁, hc, ?_, ?_, hR₁.fit⟩
  · rw [replayU_congr _ _ hF]
    exact replayU_of_xrun H F _ _ _ hc
  · rw [commits_append, hl, List.append_nil]
    exact hR₁.commits_eq

theorem replayU_innerCut_split {n : ℕ} (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) {d : Digest}
    {s s' : VerifierProgramState} {tr : WhirTrace}
    (hrep : replayU F (innerProgramCut n d) s = some ((true, tr), s')) :
    ∃ hR, skelReplay F (skInner (depth n)) [] s = some (hR, s') ∧
      WhirExt.decWhirCutS (generated (depth n)) (hR.drop (mOff (depth n))) = some tr := by
  obtain ⟨hist, ha, hsk⟩ := skelReplay_of_replayU F _ s [] hrep
  exact ⟨hist, hsk _ ((skel_innerCut n lo hi hs d).1 [] hist _ ha), dec_innerCut n lo hi hs d hist _ ha⟩

end MldsaGkr.Extraction.Scheduled
