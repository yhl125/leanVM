import InnerProver.Sponge.Batch

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge Bridge.StatementTree Bridge.PhysicalKeccak Values

theorem parent_set (n : Nat) (h : Array Digest) (i j : Nat) (d : Digest) (le : i ≤ j) :
    parent n (h.set! i d) j = parent n h j := by
  unfold parent
  split
  · next eq =>
    have := eq_of_beq eq
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
  · next ne =>
    have : j ≠ 0 := by simpa using ne
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega)]

theorem placed_step {n : Nat} {b : Batch n} {a : Tables} (i : Nat) (hi : i < size n)
    (p : Placed b (size n) (i+1) a) : Placed b (size n) i (setRow n a i) := by
  let v := call a.1[i]! 21 (parent n a.2 i)
  have r := p.rows
  have s := p.heap
  refine ⟨by simp [setRow,r],by simp [setRow,s],?_⟩
  intro j hj
  obtain ⟨w,hw,o⟩ := p.get j hj
  refine ⟨w,hw,?_⟩
  let u := leafCall n j (row b j) w
  change (a.2.set! i (digestHead v.2))[size n+j]! = digestHead u.2 ∧ _
  rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
  refine ⟨o.1,?_⟩
  have old := o.2
  dsimp only [setRow]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left le_rfl,parent_set _ _ _ _ _ le_rfl,
      Array.getElem!_set!_self _ _ _ (by omega), Array.getElem!_set!_self _ _ _ (by omega)]
    rw [ite_eq_right (by omega)] at old
    rw [old]
    exact ⟨rfl,rfl⟩
  rw [Array.getElem!_set!_ne _ _ _ _ eq]
  by_cases h : i ≤ j
  · rw [ite_eq_left h,parent_set _ _ _ _ _ h,Array.getElem!_set!_ne _ _ _ _ eq]
    rw [ite_eq_left (by omega)] at old
    exact old
  · rw [ite_eq_right h]
    rw [ite_eq_right (by omega)] at old
    exact old

theorem placed {n : Nat} {b : Batch n} {a : Tables} (h : collect b = some a) :
    Placed b (size n) 0 (fill n a) := by
  have pre : Placed b (size n) (size n-size n) (fill n a) := by
    apply loop (n:=size n) (f:=reverseStep n) 0 a (fun k => Placed b (size n) (size n-k))
      (collected h)
    intro j v hv
    rw [Nat.zero_add,reverseStep,show size n-(j.val+1) = size n-1-j.val by omega]
    apply placed_step _ (by omega)
    rwa [show size n-1-j.val+1 = size n-j.val by omega]
  rwa [Nat.sub_self] at pre

theorem read_transpose (n : Nat) (a : Tables) (i : Nat) (hi : i < size n) (j : Nat)
    (hj : j < 65536) :
    readWord (shape n) (sized n (transpose n a)) i j = rd a.1[i]! j := by
  have pos : 0 < size n := Nat.two_pow_pos _
  have lt : i + size n*j < (shape n).size*65536 := by
    rw [← size_eq]
    exact lt_of_lt_of_le (b:=size n*(j+1)) (by rw [Nat.mul_succ];omega)
      (Nat.mul_le_mul_left _ hj)
  change StatementHeap.stackWord _ _ (i+size n*j) = _
  rw [StatementHeap.stackWord,dite_eq_left lt]
  change UInt64.ofBitVec (a.1[(i+size n*j)%size n]!.getD ((i+size n*j)/size n) 0).toBitVec = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt hi,Nat.zero_add,rd,Array.getElem!_eq_getD]
  rfl

def digestAt (r : Nat → UInt64) (e : Nat) := StatementHeap.digestBytes (fun l => r (tw e l))

structure FinalRow (r : Nat → UInt64) (x : Signed) (n i : Nat) (heap : Array Digest) : Prop where
  localData : ∃ d, Local r x d
  leaf : Stored r 20 (StatementTree.leaf (decide (i < n)) i (record x))
  node : Stored r 21 (parent n heap i)
  child : heap[size n+i]! = digestAt r 20
  here : heap[i]! = digestAt r 21

theorem parent_size (n : Nat) (heap : Array Digest) (i : Nat) :
    (parent n heap i).size = 64 ∨ (parent n heap i).size = 80 := by
  have nt : nodeTag.size = 16 := rfl
  have ht : headerTag.size = 16 := rfl
  unfold parent
  split <;> simp [header,node,nt,ht]

theorem final_row {n : Nat} {b : Batch n} {a : Tables} (h : Placed b (size n) 0 a)
    (i : Nat) (hi : i < size n) :
    FinalRow (readWord (shape n) (sized n (transpose n a)) i) (row b i) n i a.2 := by
  obtain ⟨w,packEq,leafEq,nodes⟩ := h.get i hi
  rw [ite_eq_left (Nat.zero_le _)] at nodes
  let x := row b i
  let u := leafCall n i x w
  let z := call u.1 21 (parent n a.2 i)
  let r := readWord (shape n) (sized n (transpose n a)) i
  have rowEq : a.1[i]! = z.1 := nodes.1
  have read (j : Nat) (hj : j < 65536) : r j = rd z.1 j := by
    rw [← rowEq];exact read_transpose _ _ _ hi _ hj
  have hv := packed packEq
  have wide : Wide w := by rw [Wide,hv.size];decide
  have wu : Wide u.1 := call_wide wide _ _
  have hn : On 21 r (rd z.1) := fun j hj =>
    read _ (lt_trans (touch_lt (by decide) hj) (by decide))
  have hl : On 20 r (rd u.1) := by
    intro j hj
    rw [read _ (lt_trans (touch_lt (by decide) hj) (by decide))]
    exact on_later (by decide : 20 < 22) (by decide : 21 < 22) (by decide)
      u.1 (parent n a.2 i) j hj
  have bl : blocks 20 (leaf (decide (i < n)) i (record x)) = count 20 := by
    simp only [blocks,leaf,Vector.size_toArray];rfl
  have bn : blocks 21 (parent n a.2 i) = count 21 := by
    rcases parent_size n a.2 i with e|e <;> rw [blocks,e] <;> rfl
  refine ⟨local_data hv ?_, stored wide (by decide) hl, stored wu (by decide) hn,
    leafEq.trans (digest_output wide (by decide) hl bl),
    nodes.2.trans (digest_output wu (by decide) hn bn)⟩
  intro j hj ne
  have small : j < 65536 := by unfold Reserved at hj; omega
  change r j = _
  rw [read j small]
  exact (call_other u.1 (parent n a.2 i) (ne 21 (by decide) (by decide))).trans
    (call_other w (leaf (decide (i < n)) i (record x)) (ne 20 (by decide) (by decide)))

end MldsaGkr.Prover.Sponge
