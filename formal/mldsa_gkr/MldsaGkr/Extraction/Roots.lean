import MldsaGkr.Extraction.Replay

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)

open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

def isCommitOp : Sound.Op → Bool | .commit .. => true | _ => false

def rootCount (p : ℕ) : ℕ := (skInner p).countP isCommitOp

theorem roots_length_skelReplay {F : KeccakState → Option KeccakState} :
    ∀ (sk : List Sound.Op) (cs : List E) (s : VerifierProgramState) {h : List Ev} {s' : VerifierProgramState},
      skelReplay F sk cs s = some (h, s') → s'.roots.length = s.roots.length + sk.countP isCommitOp := by
  intro sk
  induction sk with
  | nil =>
    intro cs s h s' hr
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hr
    simp [← hr.2]
  | cons op sk ih =>
    intro cs s h s' hr
    rw [skelReplay_cons] at hr
    obtain ⟨⟨e, st⟩, he, hmap⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨hs, last⟩, htail, eq⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    have step : st.roots.length = s.roots.length + (if isCommitOp op then 1 else 0) := by
      cases op with
      | read | grind =>
        simp only [opStep] at he
        split at he <;> try contradiction
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp he
        cases eq
        simp [isCommitOp]
      | sample =>
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp he
        cases eq
        simp [isCommitOp]
      | «commit» =>
        simp only [opStep] at he
        split at he <;> try contradiction
        split at he <;> try contradiction
        obtain ⟨_, _, ht⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ht
        cases eq
        simp [isCommitOp]
      | query =>
        simp only [opStep] at he
        split at he <;> try contradiction
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp he
        cases eq
        simp [isCommitOp]
    rw [ih _ _ htail, List.countP_cons]
    change st.roots.length + _ = _
    rw [step]
    lia

end MldsaGkr.Extraction
