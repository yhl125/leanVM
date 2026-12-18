import MldsaGkr.Bridge.StatementTree.Keccak

namespace MldsaGkr.Bridge.StatementLeaf
open StatementTree MldsaGkr.PermutationSpec.Semantics

def pad (input : Wire) : Wire :=
  let a := (input ++ Array.replicate (136 - input.size % 136) 0).set! input.size 1
  a.set! (a.size-1) (a[a.size-1]! ^^^ 0x80)

def packLE (f : Nat → UInt8) : UInt64 :=
  (List.range 8).foldl (fun w j => w ||| ((f j).toUInt64 <<< (8*j).toUInt64)) 0

def rateWord (a : Wire) (b l : Nat) := packLE fun j => a[136*b + 8*l + j]!

def absorb (a : Wire) (s : KeccakState) (b : Nat) :=
  (List.range 17).foldl (fun (v : KeccakState) l =>
    v.setIfInBounds l (v[l]! ^^^ rateWord a b l)) s

def run (a : Wire) (n : Nat) :=
  (List.range n).foldl (fun s b => keccakF1600 (absorb a s b)) (Vector.replicate 25 0)

def digestBytes (s : KeccakState) : Digest :=
  Vector.ofFn fun i => (s[i.val/8]! >>> (8*(i.val%8)).toUInt64).toUInt8

theorem keccak_eq (input : Wire) :
    keccak256 input = digestBytes (run (pad input) ((pad input).size/136)) := by
  simp [keccak256, digestBytes, run, absorb, rateWord, packLE, pad,
    List.forIn_pure_yield_eq_foldl, List.range_eq_range']

theorem absorb_lane (a : Wire) (s : KeccakState) (b : Nat) (l : Fin 25) :
    (absorb a s b)[l.val] = s[l.val] ^^^ (if l.val < 17 then rateWord a b l.val else 0) := by
  let update := fun (v : KeccakState) k =>
    v.setIfInBounds k (v[k]! ^^^ rateWord a b k)
  suffices ∀ n, ((List.range n).foldl update s)[l.val] =
      s[l.val] ^^^ (if l.val < n then rateWord a b l.val else 0) from this 17
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [update, Vector.getElem_setIfInBounds]
    by_cases h : n = l.val
    · subst n
      simp only [ite_true, getElem!_pos (List.foldl _ s _) l.val l.isLt]
      simpa [update] using congrArg (· ^^^ rateWord a b l.val) ih
    · simpa [h, update, show l.val < n+1 ↔ l.val < n by lia] using ih

theorem pad_size (input : Wire) (hs : input.size = 1392) : (pad input).size = 1496 := by
  simp [pad, hs]

-- The suffix and the final bit occupy distinct bytes in all three statement encodings.
theorem pad_byte (m : Wire) {len : Nat} (size : (pad m).size = len)
    (room : m.size+1 < len) (i : Nat) (hi : i < len) :
    (pad m)[i]! = if i < m.size then m[i]! else if i = m.size then 1
      else if i = len-1 then 128 else 0 := by
  let a := m ++ Array.replicate (136 - m.size % 136) (0 : UInt8)
  have sz : a.size = len := by simpa only [pad, Array.size_set!] using size
  have val (j : Nat) (hj : j < len) : a[j]! = if j < m.size then m[j]! else 0 := by
    rw [getElem!_pos _ _ (sz ▸ hj)]
    simp only [a, Array.getElem_append, Array.getElem_replicate]
    split <;> simp_all
  let b := a.set! m.size 1
  change (b.set! (b.size-1) (b[b.size-1]! ^^^ 128))[i]! = _
  simp only [b, Array.size_set!, sz]
  by_cases last : i = len-1
  · subst i
    rw [Array.getElem!_set!_self _ _ _ (by rw [Array.size_set!, sz]; lia),
      Array.getElem!_set!_ne _ _ _ _ (by lia), val _ (by lia)]
    simp [show ¬len-1 < m.size by lia, show len-1 ≠ m.size by lia]
  rw [Array.getElem!_set!_ne _ _ _ _ (by lia)]
  by_cases suffix : i = m.size
  · subst i
    simp [sz, show m.size < len by lia]
  rw [Array.getElem!_set!_ne _ _ _ _ (by lia), val _ hi]
  simp [suffix, last]

end MldsaGkr.Bridge.StatementLeaf
