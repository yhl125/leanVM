import MldsaGkr.Soundness.SetsRom.Whir
import MldsaGkr.Verifier.Sets.History

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (count_depth preflight_eq Candidate)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Whir.Sound

variable (p : Params) (hp : Wide p) {n : Nat}

abbrev stackWords (n : Nat) := Verifier.Sets.stack (shape n)
noncomputable abbrev rootList := Verifier.Sets.L0 (variant p hp)
noncomputable abbrev selected (n : Nat) (h : List Ev) (q : Candidate (shape n)) :=
  q ∈ Verifier.Sets.oodLeft (variant p hp) n h
abbrev GoodCand := Verifier.Sets.goodCand (variant p hp)
abbrev badCandidate := Verifier.Sets.badQ (variant p hp)
abbrev TraceGood := Verifier.Sets.traceGood (variant p hp)

theorem rootList_eq (ok : Verifier.Sets.validCount (variant p hp) n) (h) :
    rootList p hp n h = Candidates (17+depth n) 1 ((codes p hp (depth n) 0).A) (wordOf (commits h) 0) := by
  delta rootList Verifier.Sets.L0
  rw [Verifier.Sets.fixedCodes_eq (preflight_eq _ ok)]
  rfl

theorem stackOf_generic (n : Nat) (q : Candidate (shape n)) :
    Verifier.Sets.stackOf (shape n) (depth n) q = some (stackWords n q) :=
  Verifier.Sets.stackOf_eq (shape n) q

theorem goodCand_iff (n : Nat) (x h) :
    GoodCand p hp n x h ↔ ∃ q, selected p hp n h q ∧
      GoodSet p n (Verifier.innerBytes x) (stackWords n q) := by
  delta GoodCand Verifier.Sets.goodCand
  delta selected
  simp only [Verifier.Sets.gStar_mem, stackOf_generic, Option.some.injEq,
    exists_and_left, exists_eq_left', Proof.Sets.params_variant]

theorem badCandidate_iff (n : Nat) (x h q) :
    badCandidate p hp n x h q ↔
      ¬ (selected p hp n h q ∧ GoodSet p n (Verifier.innerBytes x) (stackWords n q)) := by
  classical
  delta badCandidate Verifier.Sets.badQ selected
  simp only [ne_eq, Verifier.Sets.gStar_mem, stackOf_generic, Option.some.injEq,
    forall_eq', Proof.Sets.params_variant, not_and_or]

theorem trace_iff (ok : Verifier.Sets.validCount (variant p hp) n) (x h) :
    TraceGood p hp n x h ↔ ∀ tr, (programG p hp n x).after h = some (.ret (true,tr)) →
      Whir.Sound.traceGood (codes p hp (depth n)) 0 (lvl0Pred (17+depth n) (badCandidate p hp n x h))
        tr (commits h) := by
  delta TraceGood Verifier.Sets.traceGood
  rw [Verifier.Sets.fixedCodes_eq (preflight_eq _ ok)]

theorem goodCand_of_trace (ok : Verifier.Sets.validCount (variant p hp) n) {x h}
    (ha : (program p hp n x).after h = some (.ret true)) (hg : TraceGood p hp n x h) :
    GoodCand p hp n x h := by
  rw [← program_eq_verifier p hp] at ha
  obtain ⟨⟨_,tr⟩,l,l',rfl,ht,he⟩ := after_bind_ret ha
  obtain ⟨rfl,rfl⟩ := after_ret_eq he
  simp only [List.append_nil] at hg ⊢
  have F := root_facts p hp ((count_depth _ _).mp ok).2
  obtain ⟨q,_,hb⟩ := exists_good_candidate (codes p hp (depth n)) (by change 6 ≤ 17+depth n; lia)
    F.columns F.rate F.fold F.start _ tr _ ((trace_iff p hp ok x l).mp hg tr ht)
  rw [badCandidate_iff] at hb
  exact (goodCand_iff p hp n x l).mpr ⟨q,Classical.not_not.mp hb⟩

end MldsaGkr.Soundness.SetsRom
