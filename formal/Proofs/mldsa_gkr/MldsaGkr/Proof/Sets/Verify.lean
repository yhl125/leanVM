import MldsaGkr.Verifier.Sets.Parsing
import MldsaGkr.Verifier.Sets.Execution

namespace MldsaGkr.Proof.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Profiles (Variant)
open Verifier.Sets

/-- The inverse of the verifier's parameter map on the two supported records. -/
def variant (p : Params) (_ : Wide p) : Variant :=
  if p.k = 6 then .dsa65 else .dsa87

theorem params_variant (p : Params) (hp : Wide p) : params (variant p hp) = p := by
  rcases hp with rfl | rfl <;> rfl

theorem variant_params (v : Variant) : variant (params v) (wide v) = v := by
  cases v <;> rfl

theorem depth_le {v : Variant} {d : Nat} (ok : DepthOK v d) : d ≤ 23 := by
  exact ok.2.trans (by cases v <;> decide)

namespace Verify
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Semantics

abbrev iv (p : Params) (hp : Wide p) := Verifier.Sets.iv (variant p hp)

theorem reader (p : Params) (hp : Wide p) {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n)
    (d : Digest256) (proof : ByteArray) (size : proof.size ≤ maxProofBytes) :
    parseProof (variant p hp) n d proof =
      runProofWithHash (m := Id) keccak256 keccakF1600 (Verifier.Sets.program (variant p hp) n d)
        (keccakF1600 (seedInput (iv p hp) d)) proof.toList := by
  delta parseProof
  rw [ite_eq_left ok, ite_eq_left size]

end Verify
end MldsaGkr.Proof.Sets
