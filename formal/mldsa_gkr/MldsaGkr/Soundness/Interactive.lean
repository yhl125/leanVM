import MldsaGkr.Soundness.CensusTotal
import MldsaGkr.Proof.Interactive

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol MldsaGkr.Proof.Interactive
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open scoped ENNReal BigOperators
local notation "Strategy" => MldsaGkr.Proof.Interactive.Strategy

noncomputable def sumRows (rs : List Occurrence) := rawError ((rs.map Occurrence.numerator).sum)

private theorem sumRows_append (xs ys : List Occurrence) :
    sumRows (xs++ys) = sumRows xs + sumRows ys := by
  simp only [sumRows,rawError,List.map_append,List.sum_append,Nat.cast_add,div_eq_mul_inv,add_mul]

private theorem move_head {n s d G} {C : CertG (program n s d) G} {h q op tail}
    (fit : Fits (fun _ => True) (op::tail) q)
    (price : Boundary h → C.ε h ≤ rawError (atHistory s h).numerator) :
    (groupCosts C h q).sum ≤ sumRows (currentRow (atHistory s h) op tail) := by
  classical
  by_cases hb : Boundary h
  · obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (lastWork_iff.mpr hb)
    have hg' : (atHistory s h).lastWork = some g := hg
    cases fit <;> simp [groupCosts,currentRow,hg',Op.boundary,hb,sumRows] <;> exact price hb
  · cases fit <;> simp [groupCosts,hb]

private theorem next_tail {h q h' q' os} (nx : Next h q h' q')
    (fit : Fits (fun _ => True) os q) :
    ∃ e tail, h'=h++[e] ∧ os=EvOp e::tail ∧ Fits (fun _ => True) tail q' := by
  cases nx <;> cases fit <;> exact ⟨_,_,rfl,rfl,by first | assumption | solve_by_elim⟩

theorem run_rows {n s d G} {C : CertG (program n s d) G}
    (price : ∀ {h}, (program n s d).Reachable h → Boundary h → C.ε h ≤ rawError (atHistory s h).numerator)
    {h q es} (run : RunCosts C h q es) {os} (hr : (program n s d).Reachable h)
    (ha : (program n s d).after h = some q) (fit : Fits (fun _ => True) os q) :
    es.sum ≤ sumRows (rowsFrom s (atHistory s h) os) := by
  induction run generalizing os with
  | halt h q =>
    cases os with
    | nil => cases fit <;> simp [groupCosts]
    | cons op tail =>
      rw [rowsFrom,sumRows_append]
      exact (move_head fit (price hr)).trans le_self_add
  | step nx rest ih =>
    obtain ⟨e,tail,rfl,rfl,hfit⟩ := next_tail nx fit
    obtain ⟨reachable,after⟩ := next_valid nx hr ha
    have rem := ih reachable after hfit
    rw [cursor_snoc (depth_ge n)] at rem
    rw [List.sum_append,rowsFrom,sumRows_append]
    exact add_le_add (move_head fit (price hr)) rem

theorem interactive_root {n s d G} {C : CertG (program n s d) G}
    (price : ∀ {h}, (program n s d).Reachable h → Boundary h → C.ε h ≤ rawError (atHistory s h).numerator)
    (hd : C.D []) (hs : Checked (depth n) s) (σ : Strategy) :
    accBad σ G [] (program n s d) ≤ rawError (S s s.ℓ₀) := by
  rw [←Census.transcript_sum (depth_ge n) hs]
  apply (certG_interactive_le C σ .nil (by trivial) (by simp [after]) hd).trans
  apply iSup_le
  rintro ⟨_,run⟩
  simpa only [cursor_nil,sumRows,transcriptSum,occurrences] using!
    run_rows price run .nil (by simp [after]) (full_fits hs)

local notation "Digest256" => Verifier.Digest
local notation "q" => (Fintype.card E : ℝ≥0∞)

theorem interactive_sound (n : Nat) (_hn : 1 ≤ n) (hh : Hdr n (depth n))
    (s : Schedule (depth n)) (hs : Checked (depth n) s) (d : Digest256) (σ : Strategy) :
    ∀ G ∈ [TraceGood n s d, GoodCand n s d],
      accBad σ G [] (program n s d) ≤ S s s.ℓ₀ / q := by
  intro G mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact interactive_root (C:=cert n s d) (cert_charge hh hs) (cert_start hh hs) hs σ
  · exact interactive_root (C:=candidateCert hs d) (cert_charge hh hs) (cert_start hh hs) hs σ

#print axioms interactive_sound

end MldsaGkr
