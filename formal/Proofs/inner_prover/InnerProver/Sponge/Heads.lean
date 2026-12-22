import InnerProver.Sponge.Leaf

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.StatementTree Bridge.StatementHeap
open Bridge.SignatureHash (read_append)

private theorem short_data (a : Wire) (n : Nat) (f : Nat → UInt64)
    (sz : a.size = 8*n) (short : n < 16)
    (data : ∀ k < n, ∀ j < 8, a[8*k+j]! = byteLE (f k) j) (l : Nat) :
    chunk 21 a 0 l = blockWord n f l := by
  have hr : rate 21 = 136 := rfl
  have hc : blocks 21 a = 1 := by rw [blocks,hr];omega
  by_cases hl : l < 17
  · rw [chunk,ite_eq_left ⟨by omega,hl⟩,blockWord]
    apply word_ext
    intro j hj
    have one : byteLE 1 j = if j = 0 then 1 else 0 := by interval_cases j <;> decide
    have last : byteLE 0x8000000000000000 j = if j = 7 then 128 else 0 := by
      interval_cases j <;> decide
    have zero : byteLE 0 j = 0 := by interval_cases j <;> decide
    rw [byte_pack _ _ hj,padded_byte (by rw [hc,hr];omega) (by rw [hc,hr];omega),
      hr,hc,Nat.zero_mul,Nat.zero_add,show suffix 21 = 1 from rfl]
    by_cases lo : l < n
    · rw [ite_eq_left (by omega),ite_eq_left lo,data l lo j hj]
    split_ifs <;> first
      | omega
      | rw [zero]
      | (rw [one]; split <;> first | rfl | omega)
      | (rw [last]; split <;> first | rfl | omega)
  · simp [chunk,hr,blockWord,hl,show ¬l < n by omega,show l ≠ n by omega,show l ≠ 16 by omega]

-- StatementHeap.Heads.node_hash and header_hash identify the hash.
-- Here we need the absorbed words themselves before the first half.
theorem node_data (u v : Nat → UInt64) (l : Nat) :
    chunk 21 (node (digestBytes u) (digestBytes v)) 0 l = blockWord 10 (nodeWord u v) l := by
  have sz : nodeTag.size = 16 := rfl
  refine short_data _ _ _ (by simp [node,sz]) (by decide) ?_ _
  intro k hk j hj
  rw [node,read_append _ _ _ (by simp [sz];omega),sz]
  by_cases h : k < 2
  · rw [ite_eq_left (by omega)]
    interval_cases k <;> simp [nodeWord] <;> interval_cases j <;> decide
  rw [ite_eq_right (by omega),array_byte _ _ (by omega),vector_byte _ _ _ (by omega)]
  simp only [nodeWord,ite_eq_right (by omega : k ≠ 0),ite_eq_right (by omega : k ≠ 1)]
  split
  · rw [digest_byte _ _ (by omega),ite_eq_left (by omega),show (8*k+j-16)/8=k-2 by omega,
      show (8*k+j-16)%8=j by omega]
  · rw [digest_byte _ _ (by omega),ite_eq_right (by omega),show (8*k+j-16-32)/8=k-6 by omega,
      show (8*k+j-16-32)%8=j by omega]

theorem header_data (n : Shape) (cap : n.size ≤ 2^24) (u : Nat → UInt64) (l : Nat) :
    chunk 21 (header n.val n.depth (digestBytes u)) 0 l = blockWord 8 (headerWord n u) l := by
  have sz : headerTag.size = 16 := rfl
  refine short_data _ _ _ (by simp [header,sz]) (by decide) ?_ _
  intro k hk j hj
  rw [header,read_append _ _ _ (by simp [sz];omega),sz]
  by_cases h : k < 2
  · rw [ite_eq_left (by omega)]
    interval_cases k <;> simp [headerWord] <;> interval_cases j <;> decide
  rw [ite_eq_right (by omega),array_byte _ _ (by omega),vector_byte _ _ _ (by omega)]
  by_cases h2 : k = 2
  · subst k
    rw [ite_eq_left (by omega), show 8*2+j-16=j by omega, vector_byte _ _ _ (by omega),
      ite_eq_left (by omega), vector_byte _ _ _ (by omega),ite_eq_left (by omega)]
    exact (count_bytes n cap _ hj).symm
  by_cases h3 : k = 3
  · subst k
    rw [ite_eq_left (by omega),vector_byte _ _ _ (by omega)]
    change _ = byteLE 1 j
    interval_cases j <;> simp (disch := decide) only [vector_byte,ite_eq_left,ite_eq_right] <;> decide
  rw [ite_eq_right (by omega),digest_byte _ _ (by omega),
    show (8*k+j-16-16)/8=k-4 by omega,show (8*k+j-16-16)%8=j by omega]
  simp [headerWord,show k ≠ 0 by omega, show k ≠ 1 by omega, h2, h3]

theorem digest_output {w : Words} {e : Nat} {a : Wire} {r : Nat → UInt64}
    (hw : Wide w) (he : e < 22) (onR : On e r (rd (call w e a).1)) (eq : blocks e a = count e) :
    digestHead (call w e a).2 = digestBytes (fun l => r (Bridge.PhysicalKeccak.tw e l)) := by
  have ev : (call w e a).2 = stream r e := emitted hw he onR eq
  apply Vector.ext
  intro i hi
  rw [ev,digestHead,digestBytes,Vector.getElem_ofFn,Vector.getElem_ofFn]
  have h := stream_get r e (i/8) (i%8) (by omega) (by omega)
  rw [show 8*(i/8)+i%8=i by omega] at h
  exact h

end MldsaGkr.Prover.Sponge
