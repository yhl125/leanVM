import MldsaGkr.Bridge.StatementHeap.Block
import MldsaGkr.Bridge.StatementTree.Tree

namespace MldsaGkr.Bridge.StatementHeap
open StatementTree MldsaGkr.PermutationSpec.Semantics

def blockWord (length : Nat) (words : Nat → UInt64) (l : Nat) : UInt64 :=
  if l < length then words l else if l = length then 1
  else if l = 16 then 0x8000000000000000 else 0

private theorem hash_words (m : Wire) (k : Nat) (w : Nat → UInt64)
    (size : m.size = 8*k) (short : k < 16)
    (bytes : ∀ i < m.size, m[i]! = byteLE (w (i/8)) (i%8)) :
    keccak256 m = digestBytes (fun l => (keccakF1600
      (Vector.ofFn fun i => blockWord k w i.val))[l]!) := by
  apply one_block _ _ (by lia)
  · intro l hl j hj
    simp only [getElem!_pos (Vector.ofFn (n := 25) fun i => blockWord k w i.val) l (by lia), Vector.getElem_ofFn]
    by_cases data : l < k
    · rw [ite_eq_left (by lia), bytes _ (by lia), blockWord, ite_eq_left data]
      simp [show (8*l+j)/8 = l by lia, show (8*l+j)%8 = j by lia]
    · rw [ite_eq_right (by lia), blockWord, ite_eq_right data]
      by_cases suffix : l = k
      · subst l
        have h : ∀ j : Fin 8, byteLE 1 j = if j.val = 0 then 1 else 0 := by decide
        simp [h ⟨j,hj⟩, show (8*k+j = m.size) ↔ j = 0 by lia, show 8*k+j ≠ 135 by lia]
      · rw [ite_eq_right suffix, ite_eq_right (by lia : 8*l+j ≠ m.size)]
        by_cases last : l = 16
        · subst l
          have h : ∀ j : Fin 8, byteLE 0x8000000000000000 j = if j.val = 7 then 128 else 0 := by decide
          simp [h ⟨j,hj⟩, show (8*16+j = 135) ↔ j = 7 by lia]
        · simp [last, show 8*l+j ≠ 135 by lia, byteLE]
  · intro l lo hi
    rw [getElem!_pos (Vector.ofFn (n := 25) fun i => blockWord k w i.val) l hi, Vector.getElem_ofFn]
    simp [blockWord, show ¬ l < k by lia,
      show l ≠ k by lia, show l ≠ 16 by lia]

def nodeWord (left right : Nat → UInt64) (l : Nat) : UInt64 :=
  if l = 0 then 0x6f6e2f6173646c6d else if l = 1 then 0x00000031762f6564
  else if l < 6 then left (l-2) else right (l-6)

def headerWord (n : Shape) (root : Nat → UInt64) (l : Nat) : UInt64 :=
  if l = 0 then 0x74732f6173646c6d else if l = 1 then 0x00000031762f746d
  else if l = 2 then ((2^32 * n.depth) ||| n.val).toUInt64
  else if l = 3 then 1 else root (l-4)


private theorem append_byte (a b : Wire) (i : Nat) (hi : i < (a ++ b).size) :
    (a ++ b)[i]! = if i < a.size then a[i]! else b[i-a.size]! := by
  exact SignatureHash.read_append a b i (by simpa only [Array.size_append] using hi)

private theorem array_byte {a : Nat} (v : BytesN a) (i : Nat) (hi : i < a) :
    v.toArray[i]! = v[i]! := by
  rw [getElem!_pos v.toArray i (by simpa using hi), getElem!_pos v i hi]
  rfl

private theorem vector_byte {a b : Nat} (x : BytesN a) (y : BytesN b) (i : Nat) (hi : i < a+b) :
    (x ++ y)[i]! = if i < a then x[i]! else y[i-a]! := by
  rw [getElem!_pos (x ++ y) i hi, Vector.getElem_append]
  split <;> rename_i h
  · simp [h]
  · simp [getElem!_pos y (i-a) (by lia)]

private theorem digest_byte (w : Nat → UInt64) (i : Nat) (hi : i < 32) :
    (digestBytes w)[i]! = byteLE (w (i/8)) (i%8) := by
  rw [getElem!_pos (digestBytes w) i hi, digestBytes, Vector.getElem_ofFn]


theorem node_hash (left right : Nat → UInt64) :
    keccak256 (node (digestBytes left) (digestBytes right)) =
      digestBytes (fun l => (keccakF1600 (Vector.ofFn fun i =>
        blockWord 10 (nodeWord left right) i.val))[l]!) := by
  have sz : nodeTag.size = 16 := rfl
  apply hash_words (node (digestBytes left) (digestBytes right)) 10 (nodeWord left right) (by simp [node, sz]) (by decide)
  intro i hi
  change (nodeTag ++ (digestBytes left ++ digestBytes right).toArray)[i]! = _
  change i < (nodeTag ++ (digestBytes left ++ digestBytes right).toArray).size at hi
  simp only [append_byte _ _ i hi, sz]
  simp only [Array.size_append, sz, Vector.size_toArray] at hi
  by_cases tag : i < 16
  · simp only [ite_eq_left tag]
    have h : ∀ j : Fin 16, nodeTag[j.val]! = byteLE
        (if j.val/8 = 0 then 0x6f6e2f6173646c6d else 0x00000031762f6564) (j.val%8) := by decide
    simp only [h ⟨i,tag⟩]
    rcases (show i/8 = 0 ∨ i/8 = 1 by lia) with first | second
    · simp [nodeWord, first]
    · simp [nodeWord, second]
  · simp only [ite_eq_right tag]
    simp (disch := lia) only [array_byte, vector_byte]
    split <;> rename_i side <;>
      simp (disch := lia) only [nodeWord, ite_eq_right, ite_eq_left, digest_byte]
    · exact congrArg₂ (fun a b => byteLE (left a) b) (by lia) (by lia)
    · exact congrArg₂ (fun a b => byteLE (right a) b) (by lia) (by lia)

private theorem count_bytes (n : Shape) (cap : n.size ≤ 2^24) (j : Nat) (hj : j < 8) :
    byteLE (((2^32 * n.depth) ||| n.val).toUInt64) j =
      (le32 n.val ++ le32 n.depth)[j]! := by
  have hn : n.val < 2^32 := by have := n.count_le; lia
  have hd : n.depth < 25 := (Nat.log2_lt (by unfold Shape.size; lia)).2 (by lia)
  have fields : (le32 n.val ++ le32 n.depth)[j]! =
      if j < 4 then (n.val / 256^j).toUInt8 else (n.depth / 256^(j-4)).toUInt8 := by
    interval_cases j <;> simp <;> rfl
  rw [fields, ← Nat.two_pow_add_eq_or_of_lt hn]
  apply UInt8.toNat_inj.mp
  interval_cases j <;>
    simp [byteLE, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      UInt64.toNat_ofNat', UInt8.toNat_ofNat'] <;> lia

theorem header_hash (n : Shape) (cap : n.size ≤ 2^24) (root : Nat → UInt64) :
    keccak256 (header n.val n.depth (digestBytes root)) =
      digestBytes (fun l => (keccakF1600 (Vector.ofFn fun i =>
        blockWord 8 (headerWord n root) i.val))[l]!) := by
  have sz : headerTag.size = 16 := rfl
  let fields := le32 n.val ++ le32 n.depth ++ le32 1 ++ le32 0 ++ digestBytes root
  have hs : (header n.val n.depth (digestBytes root)).size = 64 := by
    change (headerTag ++ fields.toArray).size = _; simp [sz]
  apply hash_words (header n.val n.depth (digestBytes root)) 8 (headerWord n root) hs (by decide)
  intro i hi
  change (headerTag ++ fields.toArray)[i]! = _
  simp only [append_byte headerTag fields.toArray i hi, sz]
  rw [hs] at hi
  by_cases tag : i < 16
  · simp only [ite_eq_left tag]
    have h : ∀ j : Fin 16, headerTag[j.val]! = byteLE
        (if j.val/8 = 0 then 0x74732f6173646c6d else 0x00000031762f746d) (j.val%8) := by decide
    simp only [h ⟨i,tag⟩]
    rcases (show i/8 = 0 ∨ i/8 = 1 by lia) with first | second
    · simp [headerWord, first]
    · simp [headerWord, second]
  · simp only [ite_eq_right tag]
    simp (disch := lia) only [array_byte]
    dsimp only [fields]
    simp (disch := lia) only [vector_byte]
    by_cases count : i < 24
    · rw [show i/8 = 2 by lia, show headerWord n root 2 = ((2^32 * n.depth) ||| n.val).toUInt64 from rfl,
        count_bytes n cap _ (Nat.mod_lt _ (by decide)), show i%8 = i-16 by lia]
      simp (disch := lia) only [vector_byte, ite_eq_left]
    · by_cases layout : i < 32
      · rw [show i/8 = 3 by lia, show headerWord n root 3 = 1 from rfl]
        interval_cases i <;> simp (disch := decide) only [ite_eq_left, ite_eq_right] <;> decide
      · simp (disch := lia) only [headerWord, ite_eq_right, digest_byte]
        exact congrArg₂ (fun a b => byteLE (root a) b) (by lia) (by lia)

end MldsaGkr.Bridge.StatementHeap
