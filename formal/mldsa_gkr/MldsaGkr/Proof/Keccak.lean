import MldsaGkr.Reduction.LinearConsistency.Joint
import MldsaGkr.Proof.Keccak.Linear
import MldsaGkr.Proof.Keccak.Middle

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge
open StatementTree (Count)
open MldsaGkr.Reduction.KeccakGkr
open MldsaGkr.Reduction.LinearConsistency (ThetaTerm Claims FalseTerm)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr

variable (n : Verifier.Subject) (d : Verifier.Digest) (q : Candidate n)

/-- DigestLane reads the four public digest lanes in little-endian order. -/
theorem digest_lane (j : Fin 4) :
    StatementHeap.packLE (fun z => (Verifier.innerBytes d)[8*j.val+z]!) = d[j] := by
  change StatementLeaf.packLE _ = _
  rw [← StatementLeaf.pack_octets d[j]]
  apply StatementLeaf.pack_congr
  intro z hz
  have idx : 8*j.val + z < 32 := by have := j.isLt; lia
  rw [getElem!_pos (Verifier.innerBytes d) _ idx]
  simp only [Verifier.innerBytes, Vector.getElem_ofFn]
  have div : (8*j.val+z)/8 = j.val := by lia
  have rem : (8*j.val+z)%8 = z := by lia
  rw [div,rem,getElem!_pos d _ j.isLt]
  generalize d[j.val] = w
  interval_cases z <;> apply UInt8.toBitVec_inj.mp <;> rfl

end MldsaGkr.Proof.Keccak
