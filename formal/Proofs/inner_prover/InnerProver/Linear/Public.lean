import MldsaGkr.Proof.Protocol.CompiledMatrix
import InnerProver.Families.Boundary
import InnerProver.Rows.Messages
import InnerProver.Root.Canonical
import InnerProver.Root.Commit
import MldsaGkr.Proof.Rom.Seeds

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters
open MldsaGkr.Verifier (RowOpening KeccakResult)
open Bridge.Records Reduction LinearConsistency Proof.Protocol Root

variable {p n : Nat} {g : Stack (2^p)} {d : Verifier.Digest}
variable {k : KeccakResult} {os : List RowOpening} {vs : List InputsMsg}

/-- Exactly the active wiring and lane equations needed in addition to rows
    and boundaries. Only the head rectangle and position zero of the digest are live. -/
structure Active (n p : Nat) (d : Verifier.Digest) (g : Stack (2^p)) (k : KeccakResult) : Prop where
  pins : ∀ i f, Bridge.ConstraintWiring.Equations g i f
  heads : ∀ (i : Fin (2^p)) (j : Fin 1024), j.val/32 < 22 → j.val%32 < 25 →
    rowValue g (headRow n p i j) = 0
  digest : ∀ j, rowValue g (digestRow p d j) = 0
  lanes : ∀ l, rowValue g (laneRow n p k l) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem active_of_good (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g)
    (k : KeccakResult) (hi : k.inst.length = depth n + 7)
    (hw : Proof.Keccak.wireTrue (shape n) (sized n g) k.inst k.out) :
    Active n (depth n) (Verifier.pinDigest D) g k := by
  -- The physical row lemmas take a Subject but only read its header and the given column.
  let u : Verifier.Subject :=
    ⟨⟨shape n,header_of_tag hg.1⟩,fun _ => none,fun _ => True,fun _ => none,fun _ => none⟩
  let q := stackColumn (depth n) g
  have stack : selectedStack u q = g := by
    unfold selectedStack
    rw [show Proof.Keccak.stack u q = sized n g from stackColumn_stack n g]
    have cancel {a b : Nat} (e : a = b) (v : Stack a) :
        Bridge.BatchConclusion.reindex e (Bridge.BatchConclusion.reindex e.symm v) = v := by
      subst b
      rfl
    exact cancel (shape n).pow_depth g
  have eqs := good_views n D g hg
  have hk := eqs.2.2.2.2.2
  have wire := KeccakGkr.keccak_wiring_iff u (sized n g) D
  refine ⟨eqs.2.2.2.1,?_,?_,?_⟩
  · intro i j hj hl
    have h := wire.1.mpr hk.permutationHead i j hj hl
    have v := head_row_value u q i j
    rw [stack, show Proof.Keccak.stack u q = sized n g from stackColumn_stack n g] at v
    exact v.trans ((not_iff_not.mp (embedded_disagrees ..)).mpr h)
  · intro j
    have h := wire.2.mpr hk.digestLane j
    have v := digest_row_value u q (Verifier.pinDigest D) j
    rw [stack, show Proof.Keccak.stack u q = sized n g from stackColumn_stack n g,
      Proof.Rom.bytes_pinDigest] at v
    exact v.trans ((not_iff_not.mp (embedded_disagrees ..)).mpr h)
  · intro l
    have v := lane_row_value u q k l
    rw [stack, show Proof.Keccak.stack u q = sized n g from stackColumn_stack n g,
      Proof.Keccak.laneValue_eq _ _ hi, add_eq_zero_iff_E.mpr (hw _ l.isLt)] at v
    exact v

private theorem zero_fold {m : Nat} (hd : m ≤ locationDim) (x : Fin (drawDim p) → E)
    (rows : Fin (2^p) → Fin (2^m) → SparseRow E p)
    (ok : ∀ i j, rowValue g (rows i j) = 0) :
    rowValue g (foldRows hd x rows) = 0 := by
  simp only [foldRows, map_sum, map_smul, ok, smul_zero, Finset.sum_const_zero]

private theorem term_zero (ha : Active n p d g k) (ho : Rows.Openings g os)
    (hb : Families.Boundaries g vs) (x : Fin (drawDim p) → E) (a : ThetaTerm) :
    rowValue g (termRow (publicRows n p d os k vs) x a) = 0 := by
  cases a with
  | wiring s =>
    rw [termRow]
    cases slot s with
    | reserved => exact map_zero _
    | pins f =>
      apply zero_fold
      intro i j
      rw [familyRow_value]
      exact (family_linear_iff g i f).mpr (ha.pins i f) j
    | permutationHead =>
      apply zero_fold
      intro i j
      split
      · next h => exact ha.heads i j h.1 h.2
      · exact map_zero _
    | digestLane =>
      apply zero_fold
      intro i j
      split
      · exact ha.digest j
      · exact map_zero _
  | outLane l => exact ha.lanes l
  | middle => exact map_zero _
  | stage f s => exact hb.bf f s
  | pwClaim => exact hb.pw
  | opening j =>
    change rowValue g (openingRow (os.getD j noOpening)) = 0
    rw [opening_row_value, add_eq_zero_iff_E]
    apply ho.2.1
    rw [List.getD_eq_getElem _ _ (by rw [ho.1.1]; exact j.isLt)]
    exact List.getElem_mem ..

noncomputable def matrix (n p : Nat) (d : Verifier.Digest) (os : List RowOpening)
    (k : KeccakResult) (vs : List InputsMsg) (τ y : List E) (t : E) : SparseRow E p :=
  combined (publicRows n p d os k vs) (fun i => (τ++y).getD i.val 0) t

theorem public_sum (lo : 4 ≤ p) (ha : Active n p d g k) (ho : Rows.Openings g os)
    (hk : keccakShape p k) (hb : Families.Boundaries g vs)
    (τ y : List E) (ht : τ.length = 20) (hy : y.length = p) (t : E) :
    nativeLinear true n p d k os vs τ y t [] = lhs g (matrix n p d os k vs τ y t) := by
  have hz : rowValue g (matrix n p d os k vs τ y t) = 0 := by
    simp only [matrix, combined, map_sum, map_smul, term_zero ha ho hb, smul_zero,
      Finset.sum_const_zero]
  have value := add_eq_zero_iff_E.mp (show matrix n p d os k vs τ y t none +
    lhs g (matrix n p d os k vs τ y t) = 0 from hz)
  apply Eq.trans _ value
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lo
  have pub := matrix_public n d os k vs ho.1 hk hb.shape (τ++y) t (by simp [ht,hy])
  rw [← ht, List.take_left, List.drop_left] at pub
  exact pub

end MldsaGkr.Prover.Linear
