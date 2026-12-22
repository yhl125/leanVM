import InnerProver.Sponge.Wiring

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge Bridge.StatementTree Bridge.PhysicalKeccak

variable {n : Nat} {b : Batch n} {g : Records.Stack (shape n).size} {heap : Array Digest}

def Ready {n : Nat} (b : Batch n) (g : Records.Stack (shape n).size) (heap : Array Digest) :=
  ∀ i < size n, FinalRow (readWord (shape n) g i) (row b i) n i heap

theorem child_eq (h : Ready b g heap) {c : Nat} (hc : c < size n + size n) :
    heap[c]! = StatementHeap.digestBytes (child (shape n) g c) := by
  by_cases lt : c < size n
  · rw [(h c lt).here]
    apply congrArg StatementHeap.digestBytes
    funext l
    simp only [child,← size_eq,lt,↓reduceIte,Nat.mod_eq_of_lt lt]
  · have hi : c-size n < size n := by omega
    have eq := (h _ hi).child
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at eq
    have rem : c % size n = c-size n := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt lt),Nat.mod_eq_of_lt hi]
    rw [eq]
    apply congrArg StatementHeap.digestBytes
    funext l
    simp only [child,← size_eq,lt,↓reduceIte,rem]

theorem parent_data (h : Ready b g heap) (cap : (shape n).size ≤ 2^24)
    (i : Fin (shape n).size) (l : Nat) :
    chunk 21 (parent n heap i.val) 0 l = block (shape n) g i (loc 21 0) l := by
  change _ = if i.val = 0 then StatementHeap.blockWord 8
    (StatementHeap.headerWord (shape n) (fun a => readWord (shape n) g 1 (tw 21 a))) l
    else StatementHeap.blockWord 10
      (StatementHeap.nodeWord (child (shape n) g (2*i.val)) (child (shape n) g (2*i.val+1))) l
  have hi : i.val < size n := by rw [size_eq];exact i.isLt
  simp only [parent,beq_iff_eq]
  split
  · have one : 1 < size n := by rw [size_eq]; unfold Shape.size;omega
    rw [(h 1 one).here]
    exact header_data (shape n) cap _ l
  · rw [child_eq h (by omega),child_eq h (by omega)]
    exact node_data _ _ _

private theorem terminal_lane (i : Fin (shape n).size) (e l : Nat) (hl : l < 8) :
    (SignatureHash.terminal (stack (shape n) g) (pos (shape n) i) e)[l]! =
      readWord (shape n) g i.val (tw e l) := by
  rw [getElem!_pos _ _ (by omega),SignatureHash.terminal,Vector.getElem_ofFn]
  rfl

theorem dispatch (h : Ready b g heap) (cap : (shape n).size ≤ 2^24)
    (i : Fin (shape n).size) (e : Nat) (he : e < 22) : BankEq (shape n) g i e := by
  have f := h i.val (by rw [size_eq];exact i.isLt)
  obtain ⟨d,p⟩ := f.localData
  by_cases hm : e < 16
  · apply bank_eq he p (p.matrix e hm)
    intro k hk l
    obtain ⟨m,t⟩ := matrix_loc hm hk
    rw [count,ite_eq_left hm] at hk
    simp only [block,m,t,ite_eq_left hk]
    by_cases z : k = 0
    · subst k
      rw [matrix_data p.raw hm,ite_eq_left rfl]
      rfl
    have len : (seed (row b i.val) e).size = 34 := by simp [seed]
    simp [chunk,blocks,rate,len,hm,z,show ¬k < 1 by omega]
  have range : e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 ∨ e = 21 := by omega
  rcases range with rfl|rfl|rfl|rfl|rfl|rfl
  · apply bank_eq he p p.tr
    intro k hk l
    obtain ⟨m,t⟩ := loc_extra (by decide : 16 ≤ 16) k
    rw [show start 16 = 0 by rfl,Nat.zero_add] at t
    change k < 10 at hk
    rw [tr_data p.raw hk,block,ite_eq_right m,t,ite_eq_left hk]
    rfl
  · apply bank_eq he p p.mu
    intro k hk l
    have : k = 0 := by change k < 1 at hk;omega
    subst k
    rw [mu_data p.raw]
    change _ = SignatureHash.muBlock (stack (shape n) g) (pos (shape n) i) 0 l
    rw [SignatureHash.muBlock]
    split
    · exact (terminal_lane i _ _ (by assumption)).symm
    · rfl
  · apply bank_eq he p p.check
    intro k hk l
    obtain ⟨m,t⟩ := loc_extra (by decide : 16 ≤ 18) k
    rw [show start 18 = 11 by rfl] at t
    change k < 7 at hk
    rw [block,ite_eq_right m,t,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega), Nat.add_sub_cancel_left,SignatureHash.challengeBlock,check_data p.raw p.len hk]
    split
    · rfl
    split
    · exact (terminal_lane i _ _ (by assumption)).symm
    · rfl
  · apply bank_eq he p p.ball
    intro k hk l
    change k < 2 at hk
    interval_cases k
    · rw [ball_data p.raw];rfl
    · have len : (challenge (row b i.val)).size = 32 := by simp [challenge]
      rw [chunk,ite_eq_right (by rw [blocks,len,show rate 19 = 136 by rfl];omega)]
      rfl
  · apply bank_eq he p f.leaf
    intro k hk l
    obtain ⟨m,t⟩ := loc_extra (by decide : 16 ≤ 20) k
    rw [show start 20 = 20 by rfl] at t
    change k < 11 at hk
    rw [leaf_data (i:=i) cap p.raw hk,block,ite_eq_right m,t,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · apply bank_eq he p f.node
    intro k hk l
    have : k = 0 := by change k < 1 at hk;omega
    subst k
    exact parent_data h cap i l

end MldsaGkr.Prover.Sponge
