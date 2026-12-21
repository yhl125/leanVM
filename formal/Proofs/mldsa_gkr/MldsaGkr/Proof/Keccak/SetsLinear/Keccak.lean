import MldsaGkr.Proof.Keccak.SetsLinear.Linear
import MldsaGkr.Proof.Keccak.Sets.Middle
import MldsaGkr.Reduction.Sets.Physical
import MldsaGkr.Reduction.LinearConsistency.Joint

namespace MldsaGkr.Proof.Keccak.SetsLinear
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open MldsaGkr.Proof.Keccak.Sets
open Bridge.Sets (Stack slots position out)
open MldsaGkr.Bridge
open LeanVM.Protocol.KeccakGkr (ZeroOn)

theorem digest_lane (d : Verifier.Digest) (j : Fin 4) :
    StatementHeap.packLE (fun z => (Verifier.innerBytes d)[8*j.val+z]!) = d[j] :=
  Keccak.Sets.digest_lane d j

variable (p : Params) (hp : Wide p) (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth))

theorem halves (h : ZeroOn (Keccak.Sets.delta p hp n g) [] (Verifier.Sets.height (variant p hp) n + 6))
    (i : Fin (2^n.depth)) : Reduction.Sets.Halves p (position g i) := by
  obtain ⟨first,last⟩ := (Keccak.Sets.keccak_table_iff p hp n g).mpr h
  refine ⟨fun t ht => first i ⟨t,ht⟩, ?_⟩
  intro t ht off l
  have eq := last i ⟨t,ht⟩ l
  change (out p (position g i) t)[l.val] = Keccak.Sets.wired p hp n g i t l at eq
  rw [eq,Keccak.Sets.wired_unused p hp n g i t l off,getElem!_pos Verifier.Sets.zeroOutput _ l.isLt]
  rfl

end MldsaGkr.Proof.Keccak.SetsLinear
