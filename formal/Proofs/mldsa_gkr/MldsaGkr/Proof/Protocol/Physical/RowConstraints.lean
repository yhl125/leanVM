import MldsaGkr.Proof.Protocol.RowConstraints
import MldsaGkr.Proof.Protocol.Physical.RowAccumulator
import MldsaGkr.Proof.Protocol.Physical.RowReads
import MldsaGkr.Proof.Protocol.Physical.RowLeaves

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction
open Row
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)

open MldsaGkr.Bridge.Sets (Stack position)
open Verifier.Sets (tableData laneHeight)
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
noncomputable section

private def readOwn (ts : List Verifier.Sets.Data.RowTemplate) := ts.mapM fun t => readScalars (t.columns-t.views)
private def readsSpec (P : Prop) (ts : List Verifier.Sets.Data.RowTemplate) :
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

private def cols (v : Variant) (xs : List (List E)) (sb : List E) :=
  xs.zipIdx.map fun (x,i) => match i with
    | 5 => sb ++ x | 6 => ((xs.getD 7 []).take (tableData v .hd).views) ++ x | _ => x

private def sendColumns (v : Variant) (r τ : List E) (α β : E) (cs : List PointClaim) (c : E) :
    VerifierProgram (List RowOpening) := do
  let xs ← readOwn (Verifier.Sets.Data.rowTemplates v)
  let sb ← readScalars 11
  require (Verifier.Sets.terminal v r τ (powers α ((layout v).equations+6)) β cs (cols v xs sb) = c)
  return reportedOpen v r (cols v xs sb)

private theorem frag_eq (v : Variant) (p : Nat) (β : E) (cs : List PointClaim) :
    Verifier.Sets.rowcheckFrag v p β cs = (rowChallenges v p cs).bind (fun (τ,α,r,c) => sendColumns v r τ α β cs c) := by
  delta Verifier.Sets.rowcheckFrag rowChallenges
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
  rfl

variable (P : Params) (hp : Wide P)

/-- False cube rows or a false PRODUCT leaf reduce to a false physical column opening on the same stack. -/
def fixedRowcheckSpec {p} (hd : p ≤ 23) (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos (variant P hp)).map (·+p))
    (g : Stack (2^p)) (carry : Prop) :
    Spec (Verifier.Sets.rowcheckFrag (variant P hp) p β cs)
      (fun _ => carry ∨ (∃ i, ¬Reduction.Sets.Cubes P (position g i)) ∨ ∃ l ∈ ProductDescent.tables.zip cs, leafWrong P g β l)
      (fun os _ => carry ∨ ∃ o ∈ os, o.value ≠ openingValue g o) εmsg (rowLead P hp p) (LeanVM.Protocol.KeccakGkr.errE (laneHeight (variant P hp) p)) := by
  rw [frag_eq]
  apply (rowAfterProductSpec P hp hd β cs g carry shape).bind'
  rintro ⟨τ,α,r,c⟩
  let pre := τ.length = dim (variant P hp) p ∧ r.length = dim (variant P hp) p ∧ (carry ∨ c ≠ MvPolynomial.eval
      (fun i => r.getD i.val 0) (row_table_poly (variant P hp) (rowPrior (variant P hp) β cs) g (fun i => τ.getD i.val 0) α))
  unfold sendColumns
  apply (readsSpec pre (Verifier.Sets.Data.rowTemplates (variant P hp))).bind'
  intro xs
  have cap : LeanVM.Protocol.KeccakGkr.errE (laneHeight (variant P hp) p) ≤ εmsg := by
    simpa only [LeanVM.Protocol.KeccakGkr.errE,rawError,div_eq_mul_inv] using
      (raw_le (n := laneHeight (variant P hp) p) (by
        have h : (layout (variant P hp)).keccakLog ≤ 9 := by rcases hp with rfl|rfl <;> decide
        delta laneHeight
        omega))
  apply (readNSuccSpec (fun _ => pre ∧ OwnShape (variant P hp) xs) (fun _ _ h => h) cap 10).bind'
  intro sb
  apply (Spec.require (Post := fun _ _ => carry ∨ ∃ o ∈ reportedOpen (variant P hp) r (cols (variant P hp) xs sb), o.value ≠ openingValue g o) _).bind'
  · intro _
    exact (Spec.ret _).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · rintro _ ⟨hb,⟨hτ,hr,hc⟩,hs⟩ pass
    apply hc.imp_right
    intro wrong
    by_contra! truth
    apply wrong
    have ec : cols (variant P hp) xs sb = Verifier.tables.map (readColumns (variant P hp) xs sb) := read_columns_list (variant P hp) xs sb hs
    rw [ec] at pass truth
    exact pass.symm.trans (terminal_value (variant P hp) β α cs shape g τ r hτ hr _
      (reported_columns (variant P hp) g _ r hr xs sb hs hb truth))

/-- The actual row constraints retains SEP and GoodCand and consumes both kinds of incoming row obligation. -/
def rowcheckSpec (n : Verifier.Sets.Subject (variant P hp)) (hd : n.depth ≤ 23) (d : Verifier.Digest)
    (base : List Ev) (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos (variant P hp)).map (·+n.depth))
    (pending : Verifier.Sets.Candidate n.toHeaderShape.toShape → Prop) :
    Spec (Verifier.Sets.rowcheckFrag (variant P hp) n.depth β cs)
      (fun _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ (∃ i, ¬Reduction.Sets.Cubes P (position (selectedStack P hp n q) i)) ∨
          ∃ l ∈ ProductDescent.tables.zip cs, leafWrong P (selectedStack P hp n q) β l))
      (fun os _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ ∃ o ∈ os, o.value ≠ openingValue (selectedStack P hp n q) o)) εmsg (rowLead P hp n.depth) (LeanVM.Protocol.KeccakGkr.errE (laneHeight (variant P hp) n.depth)) := by
  cases sel : n.winner base with
  | none =>
    apply ((fixedRowcheckSpec P hp hd β cs shape (fun _ => 0) True).frame (fun _ => n.separated base)
      (fun _ _ h => h)).mono (fun _ h => ⟨h.1,Or.inl trivial⟩)
      (fun _ _ h => ⟨h.1,Or.inr fun _ e => by contradiction⟩) le_rfl le_rfl le_rfl
  | some q =>
    apply ((fixedRowcheckSpec P hp hd β cs shape (selectedStack P hp n q) (n.good d base ∨ pending q)).frame
      (fun _ => n.separated base) (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨h,hg|rest⟩
      · exact ⟨h,Or.inl (Or.inl hg)⟩
      · exact ⟨h,(rest q rfl).imp_left Or.inr⟩
    · rintro os _ ⟨h,(hg|rem)|bad⟩
      · exact ⟨h,Or.inl hg⟩
      · exact ⟨h,Or.inr fun _ e => by cases e; exact Or.inl rem⟩
      · exact ⟨h,Or.inr fun _ e => by cases e; exact Or.inr bad⟩

end
end MldsaGkr.Proof.Protocol.Physical
