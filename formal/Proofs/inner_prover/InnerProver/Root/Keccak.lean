import InnerProver.Root.Views

namespace MldsaGkr.Prover.PackedEq
open Bridge Bridge.Records Bridge.StatementTree Bridge.PhysicalKeccak

variable {n : Shape} {g a : Stack n.size} (h : PackedEq g a)
include h

theorem readWord_eq (i w : Nat) (hi : i < n.size) (hw : w < 43026) :
    readWord n g i w = readWord n a i w := by
  rw [readWord, readWord, n.pow_depth]
  exact h.word_eq ⟨i,hi⟩ w hw

private theorem word_at (i : Fin n.size) (w : Nat) (hw : w < 43026) :
    SignatureHash.word (stack n g) (pos n i) w = SignatureHash.word (stack n a) (pos n i) w :=
  h.readWord_eq _ w i.isLt hw

theorem state_eq (i : Fin n.size) (t : Nat) (s : Fin 2) :
    state n g i t s = state n a i t s := by
  apply Vector.ext
  intro l hl
  simp only [state, SignatureHash.stateAt, Permutation.committedState, Vector.getElem_ofFn]
  exact h.readWord_eq _ _ i.isLt (by omega)

private theorem terminal_eq (i : Fin n.size) (e : Nat) (he : e < 22) :
    SignatureHash.terminal (stack n g) (pos n i) e =
      SignatureHash.terminal (stack n a) (pos n i) e := by
  apply Vector.ext
  intro l hl
  simp only [SignatureHash.terminal, Vector.getElem_ofFn]
  exact h.word_at i _ (by omega)

private theorem heap_eq (i : Fin n.size) (l : Nat) :
    (if i.val = 0 then StatementHeap.blockWord 8
        (StatementHeap.headerWord n (fun j => readWord n g 1 (tw 21 j))) l
      else StatementHeap.blockWord 10
        (StatementHeap.nodeWord (child n g (2*i.val)) (child n g (2*i.val+1))) l) =
    (if i.val = 0 then StatementHeap.blockWord 8
        (StatementHeap.headerWord n (fun j => readWord n a 1 (tw 21 j))) l
      else StatementHeap.blockWord 10
        (StatementHeap.nodeWord (child n a (2*i.val)) (child n a (2*i.val+1))) l) := by
  have sz : 16 ≤ n.size := Nat.le_max_left ..
  have pick (c j : Nat) (hj : j < 4) : child n g c j = child n a c j := by
    apply h.readWord_eq _ _ (Nat.mod_lt _ (by omega))
    unfold tw
    split <;> omega
  simp only [StatementHeap.blockWord, StatementHeap.headerWord, StatementHeap.nodeWord, tw]
  split_ifs <;> first
    | rfl
    | exact pick _ _ (by omega)
    | exact h.readWord_eq _ _ (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem block_eq (i : Fin n.size) (t l : Nat) :
    block n g i t l = block n a i t l := by
  have seed (f : Records.Field) (tag : UInt64) (last : Nat) :
      SamplerStreams.headLane (stack n g) (pos n i) f tag last l =
      SamplerStreams.headLane (stack n a) (pos n i) f tag last l := by
    unfold SamplerStreams.headLane
    split
    · exact h.word_at i _ (by cases f <;> simp only [Field.base] <;> omega)
    · rfl
  have leaf (b : Nat) : StatementLeaf.block n (stack n g) i b l =
      StatementLeaf.block n (stack n a) i b l := by
    simp only [StatementLeaf.block, SignatureHash.rawWord, Records.Field.base]
    split_ifs <;> first | rfl | exact h.word_at i _ (by omega)
  have tr (b : Nat) : SignatureHash.trBlock (stack n g) (pos n i) b l =
      SignatureHash.trBlock (stack n a) (pos n i) b l := by
    unfold SignatureHash.trBlock
    split_ifs <;> first | rfl | exact h.word_at i _ (by omega)
  have mu : SignatureHash.muBlock (stack n g) (pos n i) 0 l =
      SignatureHash.muBlock (stack n a) (pos n i) 0 l := by
    simp only [SignatureHash.muBlock, h.terminal_eq i 16 (by decide), SignatureHash.rawWord]
    split_ifs <;> simp (disch := omega) only [h.word_at]
  have ch (b : Nat) : SignatureHash.challengeBlock (stack n g) (pos n i) b l =
      SignatureHash.challengeBlock (stack n a) (pos n i) b l := by
    simp only [SignatureHash.challengeBlock, h.terminal_eq i 17 (by decide), SignatureHash.rawWord]
    split_ifs <;> first | rfl | exact h.word_at i _ (by omega)
  simp only [block, seed, leaf, tr, mu, ch, h.heap_eq]

theorem wired_eq (i : Fin n.size) (t l : Nat) (ht : t < 128) (hl : l < 25) :
    wired n g i t l = wired n a i t l := by
  simp (disch := first | omega | split <;> omega) only
    [wired, h.block_eq, group, SignatureHash.slot, iw, tw, h.readWord_eq]
  rfl

theorem output_eq (i : Fin n.size) (t : Nat) (ht : t < 128) :
    output n g i t = output n a i t := by
  apply Vector.ext
  intro l hl
  simp only [output, Vector.getElem_ofFn]
  exact h.wired_eq i t l ht hl

theorem keccak (D : Digest) (ha : Equations n a D) : Equations n g D := by
  constructor
  · intro i t l
    rw [h.state_eq, h.state_eq]
    exact ha.first i t l
  · intro i t l
    rw [h.state_eq, h.wired_eq _ _ _ t.isLt l.isLt]
    exact ha.second i t l
  · intro i j l
    have ht : headSlot j < 128 := by
      simp only [headSlot, SignatureHash.slot]
      split
      · omega
      · split <;> decide
    rw [h.block_eq, h.readWord_eq _ _ i.isLt (by unfold iw; omega)]
    exact ha.permutationHead i j l
  · intro l
    have sz : 16 ≤ n.size := Nat.le_max_left ..
    rw [h.readWord_eq 0 _ (by omega) (by unfold tw; omega)]
    exact ha.digestLane l

end MldsaGkr.Prover.PackedEq
