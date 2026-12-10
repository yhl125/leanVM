import MldsaGkr.Soundness.Rom
import MldsaGkr.WhirExt.Geometry
import LeanVM.Protocol.Rpm.Cost

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.WhirExt (shortWidth)

open LeanVM LeanVM.Rpm OracleComp OracleSpec
open scoped ENNReal

def Short4 (t : KeccakCalls.Domain) : Prop := hashBlocks t ≤ 4

private theorem allQ_queryF4 (s : KeccakState) : AllQueriesSatisfy (callKeccakF1600 s) Short4 :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inr s) Short4).mpr (by decide : 1 ≤ 4)

private theorem allQ_queryH4 {x : Bytes} (h : x.length ≤ 543) : AllQueriesSatisfy (callKeccak256 x) Short4 :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inl x) Short4).mpr (by
    change x.length / 136 + 1 ≤ 4
    lia)

private theorem allQ_pure4 {α : Type} (a : α) : AllQueriesSatisfy (pure a : OracleComp KeccakCalls α) Short4 :=
  allQueriesSatisfy_pure _ _

private theorem allQ_duplex4 (sp : Sponge) : AllQueriesSatisfy (duplex callKeccakF1600 sp) Short4 :=
  allQueriesSatisfy_bind (allQ_queryF4 _) fun _ ↦ allQ_pure4 _

private theorem allQ_absorb4 (sp : Sponge) (x : E) (tag : ℕ) :
    AllQueriesSatisfy (Compile.absorb callKeccakF1600 sp x tag) Short4 := by
  unfold Compile.absorb
  split
  · exact allQueriesSatisfy_bind (allQ_duplex4 sp) fun _ ↦ allQ_pure4 _
  · exact allQueriesSatisfy_bind (allQ_pure4 _) fun _ ↦ allQ_pure4 _

private theorem allQ_squeeze4 (sp : Sponge) : AllQueriesSatisfy (squeeze callKeccakF1600 sp) Short4 := by
  unfold squeeze
  split
  · exact allQ_pure4 _
  · exact allQueriesSatisfy_bind (allQ_duplex4 sp) fun _ ↦ allQ_pure4 _

private theorem allQ_absorbNonce4 (sp : Sponge) (n : E) :
    AllQueriesSatisfy (absorbNonce callKeccakF1600 sp n) Short4 :=
  allQueriesSatisfy_bind (allQ_absorb4 _ _ _) fun _ ↦
    allQueriesSatisfy_bind (allQ_duplex4 _) fun _ ↦ allQ_pure4 _

theorem allQ_open4 (root : Digest256) (height : ℕ) {width row : ℕ} (hw : width ≤ 64) (hr : row ≤ 64) (ps : List ℕ) (bytes : Bytes) :
    AllQueriesSatisfy (openWithHash callKeccak256 root height width row ps bytes) Short4 :=
  openWithHash_induction callKeccak256 (fun {_} c (_ : ℕ) ↦ AllQueriesSatisfy c Short4)
    (fun a ↦ allQ_pure4 a) (fun _ _ _ _ hx hf ↦ allQueriesSatisfy_bind hx hf)
    (fun _ _ _ _ h ↦ h) root height width row ps bytes
    (fun _ hl ↦ allQ_queryH4 (by rw [flatMap_kBytes_length, hl]; lia))
    (fun _ _ ↦ allQ_queryH4 (by simp [digestBytes_length]))

theorem allQ_run4 {α : Type} : ∀ (P : VerifierProgram α) (s : VerifierProgramState),
    WidthsLE 64 P → Rows (fun _ ↦ True) P →
    (∀ r ∈ s.roots, r.2.2.1 ≤ 64 ∧ r.2.2.2 ≤ 64) →
    AllQueriesSatisfy (Compile.runWithHash callKeccak256 callKeccakF1600 P s) Short4
  | .ret _, _, _, _, _ => allQueriesSatisfy_pure _ _
  | .fail, _, _, _, _ => allQueriesSatisfy_pure _ _
  | .read k, s, hP, hC, hr => by
    simp only [Compile.runWithHash]
    split
    · exact allQueriesSatisfy_bind (allQ_absorb4 _ _ _) fun sp ↦
        allQ_run4 _ _ (hP _) (hC _) hr
    · exact allQueriesSatisfy_pure _ _
  | .sample k, s, hP, hC, hr => by
    simp only [Compile.runWithHash]
    refine allQueriesSatisfy_bind (allQ_squeeze4 _) fun r ↦ ?_
    obtain ⟨c, sp⟩ := r
    exact allQ_run4 _ _ (hP _) (hC _) hr
  | .grind bits k, s, hP, hC, hr => by
    simp only [Compile.runWithHash]
    split
    · refine allQueriesSatisfy_bind (allQ_absorbNonce4 _ _) fun r ↦ ?_
      obtain ⟨c, sp'⟩ := r
      split
      · exact allQ_run4 _ _ hP hC hr
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | .commit ht width row k, s, hP, hC, hr => by
    simp only [Compile.runWithHash]
    split
    · split
      · refine allQueriesSatisfy_bind (allQ_absorb4 _ _ _) fun sp ↦
          allQueriesSatisfy_bind (allQ_absorb4 _ _ _) fun sp' ↦ ?_
        refine allQ_run4 _ _ hP.2 hC.2 fun r hr' ↦ ?_
        rcases List.mem_append.mp hr' with h | h
        · exact hr r h
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨hP.1, hC.1.trans hP.1⟩
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | .query i ps k, s, hP, hC, hr => by
    simp only [Compile.runWithHash]
    split
    · rename_i root ht width row hi
      have hroot := hr _ (List.mem_of_getElem? hi)
      refine allQueriesSatisfy_bind (allQ_open4 root ht hroot.1 hroot.2 ps s.proof) fun o ↦ ?_
      split
      · exact allQ_run4 _ _ (hP _) (hC _) hr
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

theorem widths_of_fits {α : Type} {Q : α → Prop} {P : VerifierProgram α} {ops}
    (hf : Verifier.Fits Q ops P) (hw : ops.all shortWidth) : WidthsLE 64 P := by
  induction hf with
  | ret | fail => trivial
  | read _ ih | draw _ ih | query _ ih =>
    simp only [List.all_cons, shortWidth, Bool.true_and] at hw
    exact fun x ↦ ih x hw
  | work _ ih =>
    simp only [List.all_cons, shortWidth, Bool.true_and] at hw
    exact ih hw
  | commit _ ih =>
    simp only [List.all_cons, shortWidth, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1, ih hw.2⟩

theorem allQ_verifier4 (P : VerifierProgram Bool) (z : Digest × Proof)
    (hw : WidthsLE 64 P) (hr : Rows (fun _ ↦ True) P) :
    AllQueriesSatisfy (verifierComp (Proof.Rom.innerSeed z.1) P z.2) Short4 := by
  unfold verifierComp Compile.Rom.verify
  refine allQueriesSatisfy_bind (oa := (Proof.Rom.innerSeed z.1).run callKeccak256 callKeccakF1600) ?_ fun seed ↦ ?_
  · simpa only [Proof.Rom.innerSeed, Seed.run, Seed.hsRun, pure_bind] using
      allQ_queryF4 (seedInput Proof.Verify.iv z.1)
  · unfold runProofWithHash
    refine allQueriesSatisfy_bind (allQ_run4 _ _ hw hr
      (fun _ h ↦ by simp at h)) fun o ↦ ?_
    split <;> exact allQueriesSatisfy_pure _ _

end MldsaGkr.Extraction
