import InnerProver.Linear.Words
import InnerProver.Linear.Public

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover Finset
open MldsaGkr.Verifier (RowOpening KeccakResult)
open Reduction LinearConsistency TerminalDraw Proof.Protocol

variable {p : Nat} {A : Type} {observe : A → E} {push : Push p A} {M : SparseRow E p →ₗ[E] E}
variable {os : List RowOpening}

theorem boundary_add (h : Tracks push observe M) (w : E) (f : Family) (v : InputsMsg)
    (stage : Nat) : Adds observe (boundary push w f v stage) (w * M (inputRowAt p f v stage)) := by
  simp only [boundary,inputRowAt,familyRowAt,map_add,h.lit,zero_add,map_sum,map_smul,
    smul_eq_mul,mul_sum]
  apply adds_each
  intro m
  apply adds_each
  intro s
  split
  · next e =>
      simp only [e,zero_mul,mul_zero,sum_const_zero]
      exact adds_id
  · rw [sum_comm]
    apply adds_each
    intro j
    apply adds_each
    intro i
    have pos : (Array.ofFn fun i : Fin (2^p) => gadgetPosition p v.1 i).getD i 0 =
        gadgetPosition p v.1 i := by simp [Array.getD_eq_getD_getElem?]
    have ws : v.1.weights.toArray.getD j 0 = v.1.weights.getD j 0 := by
      rw [getD_toList,List.toList_toArray]
    rw [ws,pos,bitFormRow,map_add,h.lit,zero_add,map_list_sum,List.map_map]
    simp only [Function.comp_def]
    convert bits_add h i (localForm f m s j).2
      (w * gadgetLocal p f v.1 stage m s * v.1.weights.getD j 0 * gadgetPosition p v.1 i)
      using 1
    ring

/-- A single sparse traversal computes any linear observation killing the constant column. -/
theorem emit_add (h : Tracks push observe M) (n : Nat) (d : Verifier.Digest) (ho : openingShape p os)
    (k : KeccakResult) (vs : List InputsMsg) (τ y : List E) (ht : τ.length = 20)
    (hy : y.length = p) (t : E) :
    Adds observe (emit push n os k vs τ y t) (M (matrix n p d os k vs τ y t)) := by
  simp only [emit,matrix,combined,map_sum,map_smul,smul_eq_mul]
  apply adds_each
  intro j
  have th := theta_get t j
  unfold thetaArray at th
  rw [th]
  cases termAt j with
  | wiring s =>
    cases e : slot s with
    | reserved =>
      simp only [termRow,e,map_zero,mul_zero]
      exact adds_id
    | pins f =>
      simp only [termRow,e]
      exact flat_add h τ y ht hy _ f
    | permutationHead =>
      simp only [termRow,e]
      have a := head_add (n := n) (d := d) (k := k) (os := os) (vs := vs) h τ y ht hy (t^j.val)
      rw [termRow,wiring_slot_family.2.1] at a
      exact a
    | digestLane =>
      simp only [termRow,e]
      have a := digest_add (n := n) (d := d) (k := k) (os := os) (vs := vs) h τ y ht hy (t^j.val)
      rw [termRow,wiring_slot_family.2.2.1] at a
      exact a
  | outLane l => exact lane_add h n k _ l
  | middle =>
    change Adds observe id (_ * M 0)
    rw [map_zero,mul_zero]
    exact adds_id
  | opening r =>
    apply opening_add h _ (os.getD r noOpening)
    apply ho.2
    rw [List.getD_eq_getElem _ _ (by rw [ho.1]; exact r.isLt)]
    exact List.getElem_mem ..
  | stage f s => exact boundary_add h _ (bfFamily f) (vs.getD f noInput) s
  | pwClaim => exact boundary_add h _ .pw (vs.getD 3 noInput) 0

end MldsaGkr.Prover.Linear
