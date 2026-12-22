import InnerProver.Linear.Fold

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakGkr Finset
open MldsaGkr.Verifier (KeccakResult)
open Bridge.ConstraintWiring Reduction LinearConsistency KeccakGkr Proof.Protocol

variable {p n : Nat} {A : Type} {observe : A → E} {push : Push p A} {M : SparseRow E p →ₗ[E] E}
variable {d : Verifier.Digest} {os : List Verifier.RowOpening} {k : KeccakResult} {vs : List InputsMsg}

private theorem word_add (h : Tracks push observe M) (w : E) (i a : Nat) :
    Adds observe (sendWord push w i a) (w * M (wordRow p i a)) := by
  unfold sendWord wordRow
  split
  · simp only [packedWordRow,map_sum,map_smul,smul_eq_mul,mul_sum,← mul_assoc]
    exact adds_each fun j => h.cell _ _ _
  · rw [map_zero,mul_zero]
    exact adds_id

private noncomputable def total (M : SparseRow E p →ₗ[E] E) (ws : Words) :=
  (ws.map fun k => M (wordRow p k.1 k.2)).sum

private theorem words_add (h : Tracks push observe M) (w : E) (ws : Words) :
    Adds observe (words push w ws) (w * total M ws) := by
  rw [total,← List.sum_map_mul_left]
  exact adds_list ws _ _ (fun z => word_add h w z.1 z.2)

private theorem total_append (a b : Words) :
    total M (a ++ b) = total M a + total M b := by simp [total]

private theorem total_word (i w : Nat) : total M (word i w) = M (wordRow p i w) := by
  simp [total,word]

private theorem total_nil : total M [] = 0 := rfl

set_option maxRecDepth 8192 in
private theorem total_block (h : Tracks push observe M) (n i t l : Nat) :
    total M (block n p i t l) = M (blockRow n p i t l) := by
  rw [map_block,block]
  simp only [Native.block,apply_ite (total M),total_word,total_nil,total_append,literalRow,h.lit]
  rfl

private theorem total_output (h : Tracks push observe M) (n i t l : Nat) :
    total M (output n p i t l) = M (outputRow n p i t l) := by
  rw [map_output,output]
  unfold Native.output
  dsimp only [Id.run]
  split
  · exact total_word ..
  split
  · exact total_word ..
  split
  · exact total_word ..
  dsimp only [pure]
  rw [total_append,total_word]
  split
  · rfl
  · exact congrArg (_ + ·) ((total_block h n i _ l).trans (map_block ..))

theorem lane_add (h : Tracks push observe M) (n : Nat) (k : KeccakResult) (w : E) (l : Fin 25) :
    Adds observe (lane push n (eqTable k.inst) w l) (w * M (laneRow n p k l)) := by
  simp only [lane,laneRow,map_add,h.lit,zero_add,map_sum,map_smul,smul_eq_mul,mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply adds_each
  intro i
  rw [← Fin.sum_univ_eq_sum_range]
  apply adds_each
  intro t
  rw [← total_output h,← mul_assoc]
  have eq : (eqTable k.inst) = (LeanVM.Protocol.Verifier.eqKernel k.inst).toArray :=
    Array.toList_inj.mp (by simp [toList_eqTable])
  rw [eq]
  exact words_add h _ _

theorem head_add (h : Tracks push observe M) (τ y : List E) (ht : τ.length = locationDim)
    (hy : y.length = p) (w : E) :
    Adds observe (head push n τ (eqTable y) w)
      (w * M (termRow (publicRows n p d os k vs) (fun i => (τ++y).getD i.val 0) (.wiring 17))) := by
  rw [termRow,wiring_slot_family.2.1,unfold_foldRows _ τ y ht hy,mul_sum,head]
  apply adds_each
  intro i
  rw [mul_sum]
  apply adds_each
  intro j
  dsimp only
  split
  · have he : j.val < 2^(τ.take 10).length := by rw [List.length_take,ht]; exact j.isLt
    simp only [publicRows,headRow,map_add,eq_read y i.val (by rw [hy]; exact i.isLt),eq_read _ _ he]
    rw [← mul_assoc,← mul_assoc,← total_block h,← total_word,← total_append]
    exact words_add h _ _
  · simp only [map_zero,mul_zero]
    exact adds_id

theorem digest_add (h : Tracks push observe M) (τ y : List E) (ht : τ.length = locationDim)
    (hy : y.length = p) (w : E) :
    Adds observe (digest push τ (eqTable y) w)
      (w * M (termRow (publicRows n p d os k vs) (fun i => (τ++y).getD i.val 0) (.wiring 18))) := by
  rw [termRow,wiring_slot_family.2.2.1,unfold_foldRows _ τ y ht hy,mul_sum,digest]
  apply adds_each
  intro i
  split
  · next hi =>
      rw [mul_sum]
      apply adds_each
      intro j
      have he : j.val < 2^(τ.take 2).length := by rw [List.length_take,ht]; exact j.isLt
      simp only [hi,publicRows,digestRow,map_add,literalRow,h.lit,add_zero,
        eq_read y 0 (Nat.two_pow_pos _),eq_read _ _ he,← mul_assoc]
      exact word_add h _ _ _
  · simp only [map_zero,mul_zero,sum_const_zero]
    exact adds_id

end MldsaGkr.Prover.Linear
