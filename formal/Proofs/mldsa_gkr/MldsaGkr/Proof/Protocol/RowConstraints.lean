import MldsaGkr.Proof.Protocol.RowReads
import MldsaGkr.Proof.Protocol.RowAccumulator
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.Records
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
noncomputable section

local macro "rowTerminal" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.terminal))

private def readOwn (ts : List Data.RowTemplate) := ts.mapM fun t => readScalars (t.columns-t.views)
private def readsSpec (P : Prop) (ts : List Data.RowTemplate) :
    Spec (readOwn ts) (fun _ => P)
      (fun xs _ => P ∧ xs.map List.length = ts.map (fun t => t.columns-t.views)) εmsg 0 0 := by
  induction ts generalizing P with
  | nil => exact (Spec.ret []).mono (fun _ h => ⟨h,rfl⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | cons t ts ih =>
    unfold readOwn
    rw [List.mapM_cons]
    apply (readNSpec (fun _ => P) (fun _ _ h => h) zero_le (t.columns-t.views)).bind'
    intro x
    apply ((ih (x.length=t.columns-t.views ∧ P)).bind' _)
    intro xs
    apply (Spec.ret (x::xs)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    rintro _ ⟨⟨hx,h⟩,hs⟩
    exact ⟨h,by simp [hx,hs]⟩

private def sendColumns (r τ : List E) (α β : E) (cs : List PointClaim) (c : E) :
    VerifierProgram (List RowOpening) := do
  let xs ← readOwn Data.rowTemplates
  let sb ← readScalars 11
  let cols := xs.zipIdx.map fun (v,i) => match i with
    | 5 => sb ++ v | 6 => ((xs.getD 7 []).take 32) ++ v | _ => v
  require (rowTerminal r τ (powers α 457) β cs cols = c)
  return reportedOpen r xs sb

private theorem frag_eq (p : Nat) (β : E) (cs : List PointClaim) :
    rowcheckFrag p β cs = (rowChallenges p cs).bind (fun (τ,α,r,c) => sendColumns r τ α β cs c) := by
  unfold rowcheckFrag rowChallenges
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
  rfl

/-- False cube rows or a false PRODUCT leaf reduce to a false physical column opening on the same stack. -/
def fixedRowcheckSpec {p} (hp : p ≤ 53) (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p))
    (g : Stack (2^p)) (carry : Prop) :
    Spec (rowcheckFrag p β cs)
      (fun _ => carry ∨ (∃ i t, ¬CubeRows g i t) ∨ ∃ v ∈ ProductDescent.tables.zip cs, leafWrong g β v)
      (fun os _ => carry ∨ ∃ o ∈ os, o.value ≠ openingValue g o) εmsg (rowLead p) (LeanVM.Protocol.KeccakGkr.errE (p+7)) := by
  rw [frag_eq]
  apply (rowAfterProductSpec hp β cs g carry shape).bind'
  rintro ⟨τ,α,r,c⟩
  let pre := τ.length = dim p ∧ r.length = dim p ∧ (carry ∨ c ≠ MvPolynomial.eval
      (fun i => r.getD i.val 0) (row_table_poly (Protocol.rowPrior β cs) g (fun i => τ.getD i.val 0) α))
  unfold sendColumns
  apply (readsSpec pre Data.rowTemplates).bind'
  intro xs
  have cap : LeanVM.Protocol.KeccakGkr.errE (p+7) ≤ εmsg := by
    simpa only [LeanVM.Protocol.KeccakGkr.errE,rawError,div_eq_mul_inv] using
      (raw_le (n := p+7) (by omega))
  apply (readNSuccSpec (fun _ => pre ∧ OwnShape xs) (fun _ _ h => h) cap 10).bind'
  intro sb
  apply (Spec.require (Post := fun _ _ => carry ∨ ∃ o ∈ reportedOpen r xs sb, o.value ≠ openingValue g o) _).bind'
  · intro _
    exact (Spec.ret _).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · rintro _ ⟨hb,⟨hτ,hr,hc⟩,hs⟩ pass
    apply hc.imp_right
    intro wrong
    by_contra! truth
    apply wrong
    exact pass.symm.trans ((congrArg (rowTerminal r τ (powers α 457) β cs)
      (read_columns_list xs sb hs)).trans (terminal_value β α cs shape g τ r hτ hr _ (reported_columns g _ r hr xs sb hs hb truth)))

/-- The actual row constraints retains SEP and GoodCand and consumes both kinds of incoming row obligation. -/
def rowcheckSpec (n : Verifier.Subject) (hp : n.depth ≤ 53) (d : Verifier.Digest)
    (base : List Ev) (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+n.depth))
    (pending : Keccak.Candidate n → Prop) :
    Spec (rowcheckFrag n.depth β cs)
      (fun _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ (∃ i t, ¬CubeRows (selectedStack n q) i t) ∨
          ∃ v ∈ ProductDescent.tables.zip cs, leafWrong (selectedStack n q) β v))
      (fun os _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ ∃ o ∈ os, o.value ≠ openingValue (selectedStack n q) o)) εmsg (rowLead n.depth) (LeanVM.Protocol.KeccakGkr.errE (n.depth+7)) := by
  cases sel : n.winner base with
  | none =>
    apply ((fixedRowcheckSpec hp β cs shape (fun _ => 0) True).frame (fun _ => n.separated base)
      (fun _ _ h => h)).mono (fun _ h => ⟨h.1,Or.inl trivial⟩)
      (fun _ _ h => ⟨h.1,Or.inr fun _ e => by contradiction⟩) le_rfl le_rfl le_rfl
  | some q =>
    apply ((fixedRowcheckSpec hp β cs shape (selectedStack n q) (n.good d base ∨ pending q)).frame
      (fun _ => n.separated base) (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨h,hg|rest⟩
      · exact ⟨h,Or.inl (Or.inl hg)⟩
      · exact ⟨h,(rest q rfl).imp_left Or.inr⟩
    · rintro os _ ⟨h,(hg|rem)|bad⟩
      · exact ⟨h,Or.inl hg⟩
      · exact ⟨h,Or.inr fun _ e => by cases e; exact Or.inl rem⟩
      · exact ⟨h,Or.inr fun _ e => by cases e; exact Or.inr bad⟩

end
end MldsaGkr.Proof.Protocol

