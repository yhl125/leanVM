import InnerProver.Sponge.Layout

namespace MldsaGkr.Prover.Sponge
open Bridge.StatementTree Bridge.StatementHeap Values
open LeanVM.Semantics (KeccakState)

def suffix (e : Nat) : UInt8 := if e < 20 then 31 else 1
def blocks (e : Nat) (a : Wire) := a.size/rate e+1

def padded (e : Nat) (a : Wire) :=
  let x := a.push (suffix e) ++ Array.replicate (blocks e a*rate e-a.size-1) 0
  x.set! (x.size-1) (x[x.size-1]! ||| 128)

def chunk (e : Nat) (a : Wire) (b l : Nat) : UInt64 :=
  if b < blocks e a ∧ l < rate e/8 then
    packLE fun j => (padded e a)[b*rate e+8*l+j]!
  else 0

-- Values.pad_byte with the domain byte selected by the bank.
theorem padded_byte {e : Nat} {a : Wire} (hr : a.size+1 < blocks e a*rate e)
    {j : Nat} (hj : j < blocks e a*rate e) :
    (padded e a)[j]! = if j < a.size then a[j]! else if j = a.size then suffix e
      else if j+1 = blocks e a*rate e then 128 else 0 := by
  let m := blocks e a*rate e
  let v := a.push (suffix e) ++ Array.replicate (m-a.size-1) 0
  have hi : a.size+1 < m := hr
  have sz : v.size = m := by simp [v]; omega
  have val (i : Nat) (lt : i < m) : v[i]! =
      if i < a.size then a[i]! else if i = a.size then suffix e else 0 := by
    rw [getElem!_pos v i (by omega)]
    simp only [v, Array.getElem_append, Array.size_push, Array.getElem_push, Array.getElem_replicate]
    split_ifs <;> first | rfl | omega | rw [getElem!_pos a i (by omega)]
  change (v.set! (v.size-1) (v[v.size-1]! ||| 128))[j]! = _
  rw [Array.set!_eq_setIfInBounds, set_read v _ _ j (by omega), sz, val _ (by omega),
    val j hj, ite_eq_right (by omega : ¬ m-1 < a.size), ite_eq_right (by omega : ¬ m-1 = a.size)]
  change (if m-1 = j then (0 : UInt8) ||| 128 else _) =
    if j < a.size then a[j]! else if j = a.size then suffix e else if j+1 = m then 128 else 0
  change j < m at hj
  split_ifs <;> first | rfl | omega

theorem byte_octet (w : UInt64) (j : Nat) (hj : j < 8) :
    byteLE w j = Bridge.StatementLeaf.octet w j := by
  interval_cases j <;> apply UInt8.toBitVec_inj.mp <;> rfl

theorem pack_byte (w : UInt64) : packLE (byteLE w) = w :=
  (Bridge.StatementLeaf.pack_congr (byte_octet w)).trans (Bridge.StatementLeaf.pack_octets w)

theorem word_ext {u v : UInt64} (h : ∀ j < 8, byteLE u j = byteLE v j) : u = v :=
  (pack_byte u).symm.trans ((Bridge.StatementLeaf.pack_congr h).trans (pack_byte v))

theorem byte_xor (x y : UInt64) (j : Nat) (h : j < 8) :
    byteLE (x ^^^ y) j = byteLE x j ^^^ byteLE y j := by
  rw [byte_octet _ _ h, byte_octet _ _ h, byte_octet _ _ h]
  apply UInt8.toBitVec_inj.mp
  simp [Bridge.StatementLeaf.octet, BitVec.extractLsb'_xor]

theorem lane_eq (a : Wire) (o : Nat) (u : UInt64) :
    lane a o u = u ^^^ packLE (fun j => a[o+j]!) := by
  apply word_ext
  intro j hj
  rw [byte_xor _ _ j hj, byte_pack _ _ hj, byte_octet _ _ hj, byte_octet _ _ hj]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp only [Bridge.StatementLeaf.octet, UInt8.toBitVec_xor, BitVec.getLsbD_xor,
    BitVec.getLsbD_extractLsb', hz, decide_true, Bool.true_and]
  have eq := lane_bit a o u ⟨8*j+z,by omega⟩
  simp only [show (8*j+z)/8 = j by omega, show (8*j+z)%8 = z by omega] at eq
  exact eq

def mixIn (e : Nat) (a : Wire) (b : Nat) (s : KeccakState) :=
  (List.range' 0 (rate e/8)).foldl (fun v l =>
    v.set! l (lane (padded e a) (b*rate e+8*l) v[l]!)) s

def absorb (e : Nat) (a : Wire) (b : Nat) (s : KeccakState) :=
  if b < blocks e a then mixIn e a b s else s

-- Values.mix_lane generalized to the statement domain.
theorem absorb_lane (e : Nat) (a : Wire) (b : Nat) (s : KeccakState) (l : Fin 25) :
    (absorb e a b s)[l.val] = s[l.val] ^^^ chunk e a b l.val := by
  by_cases hb : b < blocks e a
  · simp only [absorb, chunk, hb, ↓reduceIte, true_and]
    let P (k : Nat) (w : KeccakState) := ∀ i : Fin 25, w[i.val] =
      if i.val < k then lane (padded e a) (b*rate e+8*i.val) s[i.val] else s[i.val]
    have hu : P (rate e/8) (mixIn e a b s) := by
      unfold mixIn
      apply loop (n:=rate e/8) 0 s P
      · simp [P]
      intro j w hw i
      simp only [Nat.zero_add, Vector.getElem_set! i.isLt, hw i]
      by_cases eq : j.val = i.val
      · simp [eq, getElem!_pos, hw i]
      · simp [eq, show i.val < j.val+1 ↔ i.val < j.val by omega]
    rw [hu l]
    split <;> simp [lane_eq]
  · simp [absorb, chunk, hb]

end MldsaGkr.Prover.Sponge
