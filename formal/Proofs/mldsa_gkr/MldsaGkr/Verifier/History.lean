import MldsaGkr.Commitments
import MldsaGkr.Verifier.ShapeRules
import MldsaGkr.Relation
import LeanVM.Protocol.Whir.Params.Iface
import LeanVM.Protocol.EndToEnd.Sound.Statements

namespace MldsaGkr.Verifier
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Bridge.StatementTree (Count)
open MldsaGkr.Bridge.InnerRelation (Good)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakHash

abbrev Digest := LeanVM.Protocol.Digest256

def innerBytes (d : Digest) : MldsaGkr.Bridge.StatementTree.Digest :=
  Vector.ofFn fun i => ((d[i.val/8]! >>> (8*(i.val%8)).toUInt64).toUInt8)

def pinDigest (bytes : MldsaGkr.Bridge.StatementTree.Digest) : Digest :=
  Vector.ofFn fun i => littleEndianLane bytes.toList i

def digestOfLanes (ls : List K) : Digest := Vector.ofFn fun i => (ls.getD i.val 0).lane

def innerRoot (d : Digest) : List Ev := ((d.toList.map K.ofLane).map Sound.wordE).map Ev.read

noncomputable def rootWord (h : List Ev) : Word := Whir.Params.openingIface.word₀ (commits h)

/-- The fixed program uses the deployed folds and the generated agreement certificate. -/
def fixedCodes (p i : Nat) :=
  Whir.Params.mkCode (((generated p).levels.map levelCert).getD i Whir.Params.junkCert)
    (Whir.Params.foldOf (16+p) 1 i)

noncomputable def L0 (μ : Nat) (h : List Ev) := Candidates μ 1 (fixedCodes (μ-16) 0).A (rootWord h)

private def sampleValue : Ev → Option E | .sample x => some x | _ => none

/-- The digest has four words. The root commitment immediately precedes the draws. -/
def pointStart (_μ : Nat) (_h : List Ev) : Nat := 5

def oodPoint (μ : Nat) (h : List Ev) : Option (Fin μ → E) := do
  let xs ← ((h.take (pointStart μ h+μ)).drop (pointStart μ h)).mapM sampleValue
  guard (xs.length = μ)
  return fun i => xs.getD i 0

def oodAnswer (μ : Nat) (h : List Ev) : Option E := do
  let .read y ← h[pointStart μ h+μ]? | none
  return y

def sep (μ : Nat) (h : List Ev) := ∃ z, oodPoint μ h = some z ∧ OodSep (L0 μ h) (List.ofFn z)

noncomputable def oodLeft (μ : Nat) (h : List Ev) : Set (Column μ) :=
  match oodPoint μ h, oodAnswer μ h with
  | some z, some c => oodCands (L0 μ h) (List.ofFn z) c
  | _, _ => ∅

private noncomputable def select {μ : Nat} (S : Set (Column μ)) : Option (Column μ) :=
  open Classical in if he : S.Nonempty then some he.choose else none

noncomputable def gStar (μ : Nat) (h : List Ev) := select (oodLeft μ h)

def stackOf (n : MldsaGkr.Bridge.StatementTree.Shape) (p : Nat) (q : Column (16+p)) : Option (Stack n.size) :=
  if hp : p = n.depth then
    some fun i => (q.values.get ⟨i.val, by
      have hs : 2^(16+p) = n.size*65536 := by rw [pow_add, hp, n.pow_depth, Nat.mul_comm]; rfl
      exact Nat.lt_of_lt_of_eq i.isLt hs.symm⟩).toBitVec
  else none

def goodCand (n : Count) (d : Digest) (h : List Ev) := ∃ q s,
  gStar (16+n.depth) h = some q ∧ stackOf n n.depth q = some s ∧ MldsaGkr.Bridge.InnerRelation.Good n (innerBytes d) s

def badQ {p : Nat} (n : Count) (d : Digest) (h : List Ev) (q : Column (16+p)) :=
  gStar (16+p) h ≠ some q ∨ ∀ s, stackOf n p q = some s → ¬ MldsaGkr.Bridge.InnerRelation.Good n (innerBytes d) s

set_option maxRecDepth 4096

private theorem uniqueLeft {μ h} : (oodLeft μ h).Subsingleton := by
  unfold oodLeft
  split
  next z c _ _ =>
    intro a ha b hb
    exact hb.2.2 a ha.1 ha.2.1
  next => exact Set.subsingleton_empty

private theorem select_mem {μ} {S : Set (Column μ)} {q : Column μ} (hs : S.Subsingleton) :
    select S = some q ↔ q ∈ S := by
  classical
  unfold select
  split
  next he =>
    rw [Option.some.injEq]
    exact ⟨fun h => h ▸ he.choose_spec, fun h => hs he.choose_spec h⟩
  next he =>
    simp only [reduceCtorEq, false_iff]
    exact fun h => he ⟨q,h⟩

theorem gStar_mem {μ h q} : gStar μ h = some q ↔ q ∈ oodLeft μ h :=
  select_mem uniqueLeft

end MldsaGkr.Verifier
