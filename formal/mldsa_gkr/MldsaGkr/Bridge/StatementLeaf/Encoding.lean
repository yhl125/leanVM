import MldsaGkr.Bridge.StatementLeaf.Words

namespace MldsaGkr.Bridge.StatementLeaf
open StatementTree Records SignatureHash

private theorem prefix_byte (s : ByteArray) (k : Nat) (hk : k < 32) (hs : 32 ≤ s.size) :
    (s.extract 0 32).data[k]! = s.data[k]! := by
  have a : k < (s.extract 0 32).data.size := by
    rw [ByteArray.size_data, ByteArray.size_extract]; lia
  have b : k < s.data.size := by rw [ByteArray.size_data]; lia
  rw [getElem!_pos (s.extract 0 32).data k a, getElem!_pos s.data k b]
  simp only [← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract, Nat.zero_add]

private theorem serialized_byte (n : Shape) (g : Stack n.size) (i : Fin n.size)
    (k : Nat) (hk : k < 1392) :
    (leaves n (decodedRows n g) i.val)[k]! =
      if k < 12 then (leafTag (decide (i.val < n.val))).toArray[k]!
      else if k < 16 then (le32 i.val).toArray[k-12]!
      else if k < 1328 then (readField g i .pk).data[k-16]!
      else if k < 1360 then (readField g i .msg).data[k-1328]!
      else (readField g i .sig).data[k-1360]! := by
  obtain ⟨hp, hm, hs⟩ := raw_lengths g i
  rw [← ByteArray.size_data] at hp hm
  have he : ((readField g i .sig).extract 0 32).data.size = 32 := by
    change ByteArray.size _ = _
    rw [ByteArray.size_extract, hs]; decide
  rw [decoded_leaves]
  simp (disch := (simp [hp, hm, he]; lia)) only [read_append, Array.size_append,
    Vector.size_toArray, hp, hm, Nat.reduceAdd]
  rw [prefix_byte _ _ (by lia) (by lia)]
  split_ifs <;> lia

private theorem first_tag (real : Bool) (j : Nat) (hj : j < 8) :
    (leafTag real).toArray[j]! = octet 0x656c2f6173646c6d j := by
  cases real <;> interval_cases j <;> rfl

private theorem indexed_tag (real : Bool) (i j : Nat) (hi : i < 2^24) (hj : j < 8) :
    (if 8+j < 12 then (leafTag real).toArray[8+j]!
      else (le32 i).toArray[8+j-12]!) = octet (indexWord real i) j := by
  have join (t : Nat) (ht : t < 2^32) :
      i <<< 32 ||| t = i * 4294967296 + t := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt ht, Nat.shiftLeft_eq]
  have high (t d : Nat) (ht : t < 4294967296) :
      (i*4294967296+t)/(4294967296*d) = i/d := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm i, Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt ht, Nat.add_zero]
  have hiword (t : Nat) (ht : t < 4294967296) :
      (i*4294967296+t)/4294967296 = i := by simpa using high t 1 ht
  cases real <;> interval_cases j <;>
    simp +decide (disch := decide) [leafTag, le32, octet, indexWord, UInt8.ext_iff, join, hiword,
      Nat.shiftRight_eq_div_pow] <;>
    first | rfl | rw [high _ 256 (by decide)] | rw [high _ 65536 (by decide)]
          | rw [high _ 16777216 (by decide)]
          | (conv_lhs => cbv); lia
  all_goals rfl

private theorem pad_octets (j : Fin 8) :
    octet 1 j.val = (if j.val = 0 then 1 else 0) ∧
    octet top j.val = (if j.val = 7 then 128 else 0) ∧ octet 0 j.val = 0 := by
  revert j; decide

theorem block_data (n : Shape) (cap : n.size ≤ 2^24) (stack : Nat → UInt64) (i : Fin n.size)
    (b l : Nat) (hb : b < 11) :
    (if l < 17 then rateWord (pad (input n stack i)) b l else 0) = block n stack i b l := by
  by_cases hl : l < 17
  · simp only [hl, ↓reduceIte, rateWord]
    refine Eq.trans (pack_congr (g := octet (block n stack i b l)) ?_) (pack_octets _)
    intro j hj
    let w := 17*b+l
    have offset : 136*b+8*l+j = 8*w+j := by dsimp [w]; lia
    have hw : w < 187 := by dsimp [w]; lia
    have size := input_size n stack i
    rw [offset, pad_byte _ (pad_size _ size) (by lia) _ (by lia), size]
    simp only [block, Nat.not_le.mpr hl, ↓reduceIte]
    change _ = octet (if w = 0 then _ else if w = 1 then _ else if w < 166 then _
      else if w < 170 then _ else if w < 174 then _ else if w = 174 then _
      else if w = 186 then _ else _) j
    by_cases data : w < 174
    · rw [ite_eq_left (show 8*w+j < 1392 by lia)]
      unfold input
      rw [serialized_byte _ _ _ _ (by lia)]
      by_cases h0 : w = 0
      · simpa [h0, show j < 12 by lia] using first_tag (decide (i.val < n.val)) j hj
      by_cases h1 : w = 1
      · have hh := indexed_tag (decide (i.val < n.val)) i.val j
            (by lia) hj
        simpa [h1, show 8+j < 16 by lia] using hh
      simp only [h0, h1, ↓reduceIte, ite_eq_right (show ¬8*w+j < 12 by lia),
        ite_eq_right (show ¬8*w+j < 16 by lia)]
      by_cases pk : w < 166
      · simp only [pk, ↓reduceIte, ite_eq_left (show 8*w+j < 1328 by lia)]
        rw [show 8*w+j-16 = 8*(w-2)+j by lia]
        exact raw_byte n stack i .pk _ _ hj (by change _ < 1312; lia)
      simp only [pk, ↓reduceIte, ite_eq_right (show ¬8*w+j < 1328 by lia)]
      by_cases msg : w < 170
      · simp only [msg, ↓reduceIte, ite_eq_left (show 8*w+j < 1360 by lia)]
        rw [show 8*w+j-1328 = 8*(w-166)+j by lia]
        exact raw_byte n stack i .msg _ _ hj (by change _ < 32; lia)
      simp only [msg, data, ↓reduceIte, ite_eq_right (show ¬8*w+j < 1360 by lia)]
      rw [show 8*w+j-1360 = 8*(w-170)+j by lia]
      exact raw_byte n stack i .sig _ _ hj (by change _ < 2420; lia)
    · have ⟨one, high, zero⟩ := pad_octets ⟨j, hj⟩
      simp only [ite_eq_right (show ¬8*w+j < 1392 by lia),
        ite_eq_right (show w ≠ 0 by lia), ite_eq_right (show w ≠ 1 by lia),
        ite_eq_right (show ¬w < 166 by lia), ite_eq_right (show ¬w < 170 by lia),
        ite_eq_right data]
      split_ifs <;> lia
  · simp [block, hl, Nat.le_of_not_gt hl]

end MldsaGkr.Bridge.StatementLeaf
