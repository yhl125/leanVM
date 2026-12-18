import MldsaGkr.Proof.Protocol.Entry
import MldsaGkr.Proof.Opening.OutsideDomain
import MldsaGkr.Proof.Opening.Whir

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
open scoped ENNReal
noncomputable section

/-- The prefix on which the candidate is selected is retained with the actual out-of-domain claim. -/
abbrev OodStep (U : ℝ≥0∞) (n : Verifier.Subject) (d : Verifier.Digest) (entry : List Ev → Prop) :=
  Spec (oodFrag n.depth) entry (fun claim h =>
    n.separated h ∧ (n.good d h ∨ ¬ n.good d h) ∧
      ∃ z y, n.point h = some z ∧ n.answer h = some y ∧ claim = oodClaim (List.ofFn z) y)
    εmsg U (rawError (5720*2^n.depth))

def fixedOodStep (L : Nat) (n : Count)
    (d : Verifier.Digest) (O : OodSeparation L n n.depth d) : OodStep (oodError L (16+n.depth)) n d (fun _ => True) :=
  O.step

def oodProductWith {U : ℝ≥0∞} (n : Verifier.Subject) (hp : n.depth ≤ 53)
    (d : Verifier.Digest) {entry : List Ev → Prop} (O : OodStep U n d entry) :
    Spec (do let o ← oodFrag n.depth; let out ← productFrag n.depth; return (o,out))
      entry (fun (o,β,cs) h => ∃ base, base <+: h ∧ n.separated base ∧
        (∃ z y, n.point base = some z ∧ n.answer base = some y ∧
          o = oodClaim (List.ofFn z) y) ∧
        (n.good d base ∨ ∀ q, n.winner base = some q →
          afterProducts n d q ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong (selectedStack n q) β i))
      εmsg U (rowLead n.depth) := by
  apply O.bind'
  intro o
  let Q := fun (out : E × List PointClaim) (h : List Ev) => ∃ base, base <+: h ∧ n.separated base ∧
    (∃ z y, n.point base = some z ∧ n.answer base = some y ∧
      o = oodClaim (List.ofFn z) y) ∧
    (n.good d base ∨ ∀ q, n.winner base = some q →
      afterProducts n d q ∨ ∃ i ∈ ProductDescent.tables.zip out.2, leafWrong (selectedStack n q) out.1 i)
  let data := fun base => ∃ z y, n.point base = some z ∧
    n.answer base = some y ∧ o = oodClaim (List.ofFn z) y
  have fixed (base : List Ev) :
      Spec (productFrag n.depth) (fun h => h = base ∧ data base ∧ n.separated base) Q εmsg (rawError (5720*2^n.depth)) (rowLead n.depth) :=
    Opening.atStart base ((productFromSep n (by lia) d base).frame (fun _ => data base) (fun _ _ h => h))
      (fun {l out} _ _ hx => ⟨base, List.prefix_append .., hx.2.1, hx.1, hx.2.2⟩)
  apply ((Spec.exPre fixed).mono (fun h hd => ⟨h,rfl,hd.2.2,hd.1⟩) (fun _ _ h => h)
    le_rfl le_rfl le_rfl).bind'
  rintro ⟨β,cs⟩
  exact (Spec.ret (o,β,cs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end MldsaGkr.Proof.Protocol
