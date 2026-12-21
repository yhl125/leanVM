import MldsaGkr.Proof.Protocol.Physical.Entry
import MldsaGkr.Proof.Opening.OutsideDomain
import MldsaGkr.Proof.Opening.Whir

namespace MldsaGkr.Proof.Protocol.Physical
open Verifier.Sets
open MldsaGkr.Verifier (PointClaim)
open MldsaGkr.Reduction
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Bridge.StatementTree (Count)
open MldsaGkr.Verifier (rawError)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
open scoped ENNReal
noncomputable section
variable (p : Params) (hp : Wide p)

/-- Keep the history at selection together with the actual out-of-domain claim. -/
abbrev OodStep (U : ℝ≥0∞) (n : Subject (variant p hp)) (d : Verifier.Digest) (entry : List Ev → Prop) :=
  Spec (oodFrag n.depth) entry (fun claim h =>
    n.separated h ∧ (n.good d h ∨ ¬ n.good d h) ∧
      ∃ z y, n.point h = some z ∧ n.answer h = some y ∧ claim = oodClaim (List.ofFn z) y)
    εmsg U (rawError ((Profiles.layout (variant p hp)).degree*2^n.depth))

def fixedOodStep (L n : Nat) (ok : Verifier.Sets.validCount (variant p hp) n)
    (d : Verifier.Digest) (O : OodSeparation (variant p hp) L n d) :
    OodStep p hp (oodError L (17+depth n)) (Verifier.Sets.subject (variant p hp) n ok) d (fun _ => True) :=
  O.step.mono (fun _ h => h)
    (fun _ _ h => ⟨h.1,Classical.em _,h.2.2⟩) le_rfl le_rfl le_rfl

def oodProductWith {U : ℝ≥0∞} (n : Subject (variant p hp)) (hd : n.depth ≤ 23)
    (d : Verifier.Digest) {entry : List Ev → Prop} (O : OodStep p hp U n d entry) :
    Spec (do let o ← oodFrag n.depth; let out ← productFrag (variant p hp) n.depth; return (o,out))
      entry (fun (o,β,cs) h => ∃ base, base <+: h ∧ n.separated base ∧
        (∃ z y, n.point base = some z ∧ n.answer base = some y ∧
          o = oodClaim (List.ofFn z) y) ∧
        (n.good d base ∨ ∀ q, n.winner base = some q →
          afterProducts p hp n d q ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong p (selectedStack p hp n q) β i))
      εmsg U (rowLead p hp n.depth) := by
  apply O.bind'
  intro o
  let Q := fun (out : E × List PointClaim) (h : List Ev) => ∃ base, base <+: h ∧ n.separated base ∧
    (∃ z y, n.point base = some z ∧ n.answer base = some y ∧
      o = oodClaim (List.ofFn z) y) ∧
    (n.good d base ∨ ∀ q, n.winner base = some q →
      afterProducts p hp n d q ∨ ∃ i ∈ ProductDescent.tables.zip out.2, leafWrong p (selectedStack p hp n q) out.1 i)
  let data := fun base => ∃ z y, n.point base = some z ∧
    n.answer base = some y ∧ o = oodClaim (List.ofFn z) y
  have fixed (base : List Ev) :
      Spec (productFrag (variant p hp) n.depth) (fun h => h = base ∧ data base ∧ n.separated base) Q εmsg (rawError ((Profiles.layout (variant p hp)).degree*2^n.depth)) (rowLead p hp n.depth) :=
    Opening.atStart base ((productFromSep p hp n d hd base).frame (fun _ => data base) (fun _ _ h => h))
      (fun {l out} _ _ hx => ⟨base, List.prefix_append .., hx.2.1, hx.1, hx.2.2⟩)
  apply ((Spec.exPre fixed).mono (fun h hd => ⟨h,rfl,hd.2.2,hd.1⟩) (fun _ _ h => h)
    le_rfl le_rfl le_rfl).bind'
  rintro ⟨β,cs⟩
  exact (Spec.ret (o,β,cs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end MldsaGkr.Proof.Protocol.Physical
