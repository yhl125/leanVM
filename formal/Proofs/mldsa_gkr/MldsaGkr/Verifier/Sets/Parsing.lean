import MldsaGkr.Verifier.Sets.Program
import MldsaGkr.Verifier.History

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Semantics

def iv (v : Variant) : Digest := Vector.ofFn fun i => (Data.iv v).getD i.val 0

def recordSize (v : Variant) := (params v).pkBytes + 32 + (params v).challengeBytes

def Data.paddingRecord (v : Variant) : List UInt8 :=
  let r := Bridge.Sets.padding (params v)
  (r.pk ++ r.msg ++ r.sigPrefix).toList

def parseRecord (v : Variant) (b : ByteArray) : Option (Bridge.Sets.Record (params v)) :=
  if b.size = recordSize v then
    let k := (params v).pkBytes
    some ⟨Vector.ofFn fun i => b[i.val]!, Vector.ofFn fun i => b[k+i.val]!,
      Vector.ofFn fun i => b[k+32+i.val]!⟩
  else none

theorem parseRecord_iff (v : Variant) (b : ByteArray) :
    (parseRecord v b).isSome = true ↔ b.size = recordSize v := by
  unfold parseRecord
  split <;> simp_all

def statement (v : Variant) (n : Nat) (records : List ByteArray) : Option Digest := do
  guard (validCount v n)
  guard (records.length = n)
  let rows ← records.mapM (parseRecord v)
  if h : n = rows.length then
    return pinDigest (digestOfSet (params v) n fun i => rows.get (i.cast h))
  else none

def maxProofBytes : Nat := 16 * 2^20

/-- Run the two-cursor reader with the registered IV. A successful return
    requires the opening interpreter to consume the entire byte string. -/
def parseProof (v : Variant) (n : Nat) (d : Digest) (proof : ByteArray) : Bool :=
  if validCount v n then
    if proof.size ≤ maxProofBytes then
      runProofWithHash (m := Id) keccak256 keccakF1600 (program v n d)
        (keccakF1600 (seedInput (iv v) d)) proof.toList
    else false
  else false

def verify (v : Variant) (n : Nat) (records : List ByteArray) (proof : ByteArray) : Bool :=
  match statement v n records with
  | some d => parseProof v n d proof
  | none => false

theorem parse_reject {v : Variant} {n : Nat} (bad : n = 0 ∨ maxCount v < n)
    (d : Digest) (proof : ByteArray) : parseProof v n d proof = false := by
  rw [parseProof, ite_eq_right (show ¬validCount v n by unfold validCount; omega)]

theorem verify_reject {v : Variant} {n : Nat} (bad : n = 0 ∨ maxCount v < n)
    (records : List ByteArray) (proof : ByteArray) : verify v n records proof = false := by
  unfold verify
  split
  · exact parse_reject bad _ _
  · rfl

theorem wrong_shape (n p : Nat) (announced : E) (wrong : announced ≠ eOfNat p) :
    (shapeFrag n p).after [.read (eOfNat n),.read announced,.read 1,.read 1] = some .fail := by
  delta shapeFrag
  simp [readScalars,readScalar,VerifierProgram.bind_eq,VerifierProgram.bind,
    VerifierProgram.pure_eq,VerifierProgram.after,require,wrong]

theorem program_wrong_depth {v : Variant} {n : Nat} (ok : validCount v n)
    (d : Digest) (announced : E) (wrong : announced ≠ eOfNat (depth n)) :
    (program v n d).after [.read (eOfNat n),.read announced,.read 1,.read 1] = some .fail := by
  rw [program,dispatch,preflight_eq v ok]
  simp only [front,VerifierProgram.bind_eq]
  rw [VerifierProgram.bind_assoc]
  exact after_bind_of_after _ _ _ (wrong_shape n _ announced wrong)

end MldsaGkr.Verifier.Sets
