import MldsaGkr.Proof.Rom.Sets.Seeds
import MldsaGkr.Proof.Rom.PrefixCost
import MldsaGkr.Verifier.Sets.Schedule

namespace MldsaGkr.Proof.Rom.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (Op reads draws)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec

variable (p : Params) (hp : Wide p)

abbrev prefixOps := Profiles.prefixOpsFor (variant p hp)
abbrev prefixCost (d : Nat) := duplexCost (prefixOps p hp d) 0 false

theorem reductions_all {d : Nat} (ok : Verifier.Sets.DepthOK (variant p hp) d) (f : Op → Bool)
    (read : f .read = true) (draw : f .draw = true) :
    (Verifier.Sets.reduceOps (variant p hp) d).all f = true := by
  rw [Verifier.Sets.transcript_eq _ ok]
  have rd (n) : (reads n).all f = true := by simp [reads,read]
  have dr (n) : (draws n).all f = true := by simp [draws,draw]
  delta Verifier.Sets.exchangeOps Profiles.Exchange.ops
  generalize variant p hp = v
  simp [List.all_flatMap, List.all_flatten, rd, dr]

theorem prefix_ok {d : Nat} (ok : Verifier.Sets.DepthOK (variant p hp) d) :
    (prefixOps p hp d).all (frontOp (d+12)) = true := by
  delta prefixOps
  rw [← Verifier.Sets.prefix_eq _ ok, List.all_append, reductions_all p hp ok _ rfl rfl, Bool.and_true]
  simp [reads,frontOp]

/-- The four header reads, root and reductions use the actual pending sponge state. -/
theorem prefix_bound {β : Type} {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n)
    (x : Verifier.Digest) (k : List StackClaim → VerifierProgram β) (b : Nat)
    (st : VerifierProgramState) (hk : st.sponge.pending.length ≤ 4)
    (hs : ∀ r ∈ st.roots, r.2.1 ≤ depth n+12)
    (tail : ∀ a, ∀ s : VerifierProgramState, s.sponge.pending.length ≤ 4 →
      (∀ r ∈ s.roots, r.2.1 ≤ depth n+12) →
      IsTotalQueryBound (runWithHash callKeccak256 callKeccakF1600 (k a) s) b) :
    IsTotalQueryBound (runWithHash callKeccak256 callKeccakF1600
      ((Verifier.Sets.front (variant p hp) n (Profiles.schedule (variant p hp) (depth n)) x).bind k) st)
      (duplexCost (prefixOps p hp (depth n)) st.sponge.pending.length st.sponge.ground.isSome + b) :=
  MldsaGkr.Proof.Rom.prefix_bound (Verifier.Sets.frontFit (Verifier.Sets.preflight_eq _ ok) x)
    k _ b (prefix_ok p hp ((Verifier.Sets.count_depth _ _).mp ok).2) st hk hs (fun a _ => tail a)

end MldsaGkr.Proof.Rom.Sets
