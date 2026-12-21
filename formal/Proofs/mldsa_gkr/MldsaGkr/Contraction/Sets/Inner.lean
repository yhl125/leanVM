import MldsaGkr.Contraction.Sets.Evaluation
import MldsaGkr.LeafFamily.Sets.Emit
import MldsaGkr.Proof.Verify
import MldsaGkr.Verifier.Sets.Program

namespace MldsaGkr.Contraction.Sets
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat)

set_option genSizeOf false
set_option genInjectivity false

def hash (b : Bytes) := digestBytes (keccak256 b)

def innerIV : Lane → Digest256
  | .ml44 => Proof.Verify.iv
  | .wide v => Verifier.Sets.iv v

def statement (l : Lane) (rows : List Bytes) : Option Bytes :=
  match l with
  | .ml44 => some (Contraction.statement hash rows)
  | .wide v => (Verifier.Sets.statement v rows.length (rows.map (fun r => ⟨r.toArray⟩))).map digestBytes

theorem statement44 (rows : List Bytes) :
    statement .ml44 rows = some (Contraction.statement hash rows) := rfl

def innerProgram (l : Lane) (n : Nat) (d : Digest256) :=
  match l with
  | .ml44 => Verifier.program n (MldsaGkr.generated (depth n)) d
  | .wide v => Verifier.Sets.program v n d

def levels (l : Lane) (p : Nat) :=
  match l with
  | .ml44 => (MldsaGkr.generated p).levels
  | .wide v => (Profiles.schedule v p).levels

/-- Each WHIR level has a query nonce. The last level sends a residual table
and its rounds in place of the next root and out-of-domain answer. -/
def openingWords (l : Lane) (p : Nat) :=
  let ls := levels l p
  (ls.zipIdx.map fun (lv,i) =>
    let (c,_,folds,_) := lv
    2*folds+1+(if i+1 = ls.length then 2^c+2*c else 3)).sum

/-- The common continuation interprets the full reader on the actual operands.
The scalar tape is expanded. Digest packing and the back reader belong to replay. -/
structure Inner where
  replay : Lane → Digest256 → Digest256 → VerifierProgram Bool → Direct E → Replay × Replay → Prop
  authenticate : Lane → Direct E → Prop
  rowAndKeccak : Lane → Direct E → Observation E → Prop
  items : (l : Lane) → Direct E → Observation E → Fin l.linearItems → E
  wiringRingWhir : Lane → Direct E → Observation E → List E → Prop

def verifyDirect (g : Inner) (r : Lane → Route E) (l : Lane) (a : Direct E) : Prop :=
  let n := a.records.length
  let p := depth n
  let obs := observe l (r l) p (a.scalars.getD · 0) (a.draws.getD · 0)
  let digest := Vector.ofFn fun i : Fin 4 => littleEndianLane a.digest i.val
  admitted l n ∧ profile l p ∧ (∀ row ∈ a.records, row.length = LeafFamily.Sets.recordSize l) ∧
  statement l a.records = some a.digest ∧
  a.scalars.take 4 = [eOfNat n,eOfNat p,1,1] ∧
  a.proof = (a.scalars.map E.toBytes).flatten ++ a.openings.reverse.flatten ∧
  a.draws.length = obs.replayed.2.1.d ∧
  a.scalars.length = obs.replayed.2.1.s + openingWords l p ∧
  g.replay l (innerIV l) digest (innerProgram l n digest) a obs.replayed ∧ g.authenticate l a ∧
  obs.roots.1 = obs.roots.2 ∧ (∀ t ∈ obs.products, passed t.2.2) ∧
  g.rowAndKeccak l a obs ∧ (∀ b ∈ obs.bundles, passed b.last.checks) ∧
  g.wiringRingWhir l a obs (List.ofFn (g.items l a obs))

theorem direct_iff (g : Inner) (l : Lane) (a : Direct E) :
    verifyDirect g compiledForms l a ↔ verifyDirect g original l a := by rw [route_eq]

end MldsaGkr.Contraction.Sets
