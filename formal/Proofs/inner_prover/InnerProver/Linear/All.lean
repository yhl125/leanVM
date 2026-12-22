import InnerProver.Linear.Tables
import InnerProver.Linear.Handoff

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.Verifier (sumcheck dot eqKernel)
open LeanVM.Protocol.KeccakGkr (slicesTrue)
open LeanVM.Prover (Script eqTable)
open MldsaGkr.Verifier (RowOpening KeccakResult)
open Bridge.Records (Stack)
open Reduction.LinearConsistency Proof.Protocol Root Linear

set_option maxRecDepth 8192

private theorem split_check (a b : Nat) (c : E) :
    sumcheck c 3 (List.replicate (a+b) none) = (do
      let (z,d) ← sumcheck c 3 (List.replicate a none)
      let (r,v) ← sumcheck d 3 (List.replicate b none)
      return (z++r,v)) := by
  induction a generalizing c with
  | zero =>
    simp only [Nat.zero_add,List.replicate_zero,sumcheck,VerifierProgram.pure_eq,
      VerifierProgram.bind_eq,VerifierProgram.ret_bind,List.nil_append]
    exact (VerifierProgram.bind_ret _).symm
  | succ a ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,sumcheck,sumcheck]
    simp only [VerifierProgram.pure_eq,VerifierProgram.bind_eq,VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind]
    apply congrArg (VerifierProgram.bind _)
    funext msg
    apply congrArg (VerifierProgram.bind _)
    funext x
    rw [ih]
    simp only [VerifierProgram.pure_eq,VerifierProgram.bind_eq,VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind,List.cons_append]

private theorem coefficient_agrees {n p : Nat} (lo : 4 ≤ p) (d : Verifier.Digest)
    (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg) (ho : openingShape p os)
    (hk : keccakShape p k) (hs : List.Forall₂ (boundaryShape p) families vs)
    (τ y : List E) (ht : τ.length = 20) (hy : y.length = p) (t : E)
    (r : List E) (hr : r.length = 22+p) :
    nativeLinear false n p d k os vs τ y t r =
      coefficient (fun i => r.getD i.val 0) (matrix n p d os k vs τ y t) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact matrix_coefficient n d os k vs ho hk hs τ y r t ht hy hr

private theorem on_column {p : Nat} (g : Stack (2^p)) (r : List E) (hr : r.length = wordDim p) :
    slicesTrue (p+10) (fun j => (stackColumn p g).values.getD j 0) r (terminal g r) ∧
    Verifier.slices (p+10) r (stackColumn p g) = sliceMsg (terminal g r) := by
  have ok : slicesTrue (p+10) (fun j => (stackColumn p g).values.getD j 0) r (terminal g r) := by
    simp only [stackColumn_read]
    exact terminal_true g r hr
  exact ⟨ok,funext fun i => (ok.2.2 i i.isLt).symm⟩

attribute [local irreducible] Follows emit rounds terminal nativeLinear

set_option maxHeartbeats 1800000 in
/-- All depths, arbitrary initial commitments and all challenges, including zero. -/
theorem lincheck_complete (n p : Nat) (lo : 4 ≤ p) (_hi : p ≤ 24) (d : Verifier.Digest)
    (g : Stack (2^p)) (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg)
    (ha : Active n p d g k) (ho : Rows.Openings g os) (hk : keccakShape p k)
    (hb : Families.Boundaries g vs) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a = b ∧ b.1.length = 16+p ∧ b.2.length = 64 ∧
      slicesTrue (p+10) (fun j => (stackColumn p g).values.getD j 0) b.1 b.2 ∧
      Verifier.slices (p+10) b.1 (stackColumn p g) = sliceMsg b.2)
      (lincheckScript n p g os k vs) (Verifier.lincheckFrag n p d os k vs) cs := by
  unfold lincheckScript Verifier.lincheckFrag
  simp only [grindingBits,VerifierProgram.grindProofOfWork,ite_true,VerifierProgram.bind_eq,
    VerifierProgram.ret_bind]
  refine Follows.bind_of (Follows.sampleN_sampleN cs 20) ?_
  rintro cs₁ τ _ ⟨rfl,rfl,ht⟩
  refine Follows.bind_of (Follows.sampleN_sampleN cs₁ p) ?_
  rintro cs₂ y _ ⟨rfl,rfl,hy⟩
  refine Follows.bind_of (Follows.sampleE_sampleE cs₂) ?_
  rintro cs₃ t _ ⟨rfl,rfl⟩
  let q := matrix n p d os k vs τ y t
  let a := emit (cross g) n os k vs τ y t (Vector.replicate _ 0)
  have hc : Crossed g q a := cross_eq g n d ho.1 k vs τ y ht hy t
  have start := (public_sum lo ha ho hk hb τ y ht hy t).trans (bit_start hc).symm
  unfold nativeLinear at start
  rw [start,show 22+p = 6+wordDim p by unfold wordDim; omega,split_check]
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,
    VerifierProgram.ret_bind]
  refine Follows.bind_of (rounds_follow cs₃ 6 _ (pairs_size a)) ?_
  rintro cs₄ zs ⟨z,c⟩ ⟨rfl,eq,hz,hc'⟩
  subst zs
  dsimp only at hz hc' ⊢
  let w := emit (bindBit (p := p) (eqTable z)) n os k vs τ y t (Vector.replicate _ 0)
  have hw : Bound z q w := Linear.bind_eq n d ho.1 k vs τ y ht hy t z hz
  rw [hc',handoff hc hz hw]
  refine Follows.bind_of (rounds_follow cs₄ (wordDim p) _ (word_size g z w)) ?_
  rintro cs₅ rs ⟨r,v⟩ ⟨rfl,eq,hr,hv⟩
  subst rs
  dsimp only at hr hv ⊢
  have send := Follows.sendList_readN cs₅ (terminal g r)
  rw [terminal_length] at send
  refine Follows.bind_of send ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  have pass : nativeLinear false n p d k os vs τ y t (z++r) *
      dot (eqKernel z) (terminal g r) = v := by
    rw [coefficient_agrees lo d os k vs ho.1 hk hb.shape τ y ht hy t _
      (by rw [List.length_append,hz,hr]; unfold wordDim; omega),hv,word_end g hz hw r hr]
  unfold nativeLinear at pass
  rw [← hz,List.take_left,List.drop_left,VerifierProgram.require,ite_eq_left pass,
    VerifierProgram.ret_bind]
  exact Follows.ret_ret ⟨rfl,rfl,hr,terminal_length g r,on_column g r hr⟩

/-- Instantiate at the stack used by the three preceding fragments. -/
theorem lincheck_good (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g)
    (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg)
    (ho : Rows.Openings g os) (hi : k.inst.length = depth n + 7) (hl : k.out.length = 25)
    (hw : Proof.Keccak.wireTrue (shape n) (sized n g) k.inst k.out)
    (hs : slicesTrue (depth n + 7) (Proof.Keccak.qk (shape n) (sized n g)) k.point k.slices)
    (hb : Families.Boundaries g vs) (cs : Commits) :
    let p := depth n
    Follows (fun cs' a b => cs' = cs ∧ a = b ∧ b.1.length = 16+p ∧ b.2.length = 64 ∧
      slicesTrue (p+10) (fun j => (stackColumn p g).values.getD j 0) b.1 b.2 ∧
      Verifier.slices (p+10) b.1 (stackColumn p g) = sliceMsg b.2)
      (lincheckScript n p g os k vs) (Verifier.lincheckFrag n p (Verifier.pinDigest D) os k vs) cs :=
  lincheck_complete n (depth n) (depth_ge n) (by have := hg.1; omega) _ g os k vs
    (active_of_good n D g hg k hi hw) ho ⟨⟨hi,hl⟩,hs.1,hs.2.1⟩ hb cs

end MldsaGkr.Prover
