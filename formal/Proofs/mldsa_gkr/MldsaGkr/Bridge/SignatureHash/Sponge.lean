import MLDSA.Spec.SHAKE
import MLDSA.Lemmas.ZEncoding.Bits

namespace MldsaGkr.Bridge.SignatureHash
open MLDSA.Spec MLDSA.Lemmas.ZEncoding

def padded (m : Message) (r : Nat := 1088) : Message :=
  let pre := m ++ #[true, true, true, true, true]
  pre ++ Array.replicate ((r-(pre.size+1)%r)%r) false ++ #[true]

abbrev bit (w : UInt64) (z : Nat) := w.toNat.testBit z

private def toggle (f : Nat → Bool) (a : KeccakState) (i : Nat) :=
  if f i then a.set! (i/64) (a[i/64]! ^^^ ((1 : UInt64) <<< UInt64.ofNat (i%64))) else a

def absorb (a : KeccakState) (f : Nat → Bool) (r : Nat := 1088) :=
  (List.range r).foldl (toggle f) a

private theorem mask_bit (i z : Nat) (hz : z < 64) :
    bit ((1 : UInt64) <<< UInt64.ofNat (i%64)) z = decide (z = i%64) := by
  generalize h : i%64 = k
  have hk : k < 64 := h ▸ Nat.mod_lt _ (by decide)
  change Nat.testBit _ z = _
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (show k < UInt64.size by change k < 2^64; lia),
    Nat.mod_eq_of_lt hk]
  change ((1 <<< k) % 2^64).testBit z = _
  rw [Nat.testBit_mod_two_pow]
  simp [hz, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

theorem fold_bits (a : KeccakState) (f : Nat → Bool) (n : Nat)
    (l : Fin 25) (z : Fin 64) :
    bit (absorb a f n)[l.val] z =
      (bit a[l.val] z).xor (if 64*l.val+z.val < n then f (64*l.val+z.val) else false) := by
  unfold absorb
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases lane : n/64 = l.val
    · by_cases active : f n
      · simp only [toggle, active, ↓reduceIte, lane, Vector.getElem_set!_self,
          getElem!_pos (List.foldl (toggle f) a (List.range n)) l.val l.isLt, bit, UInt64.toNat_xor, Nat.testBit_xor]
        change ((bit _ _).xor (bit _ _)) = _
        rw [ih, mask_bit _ _ z.isLt]
        by_cases same : z.val = n%64
        · have off : 64*l.val+z.val = n := by lia
          rw [off]
          simp [same, active]
        · have off : 64*l.val+z.val < n+1 ↔ 64*l.val+z.val < n := by lia
          simp [same, off]
      · simp only [toggle, Bool.not_eq_true _ |>.mp active, Bool.false_eq_true, ↓reduceIte, ih]
        by_cases same : 64*l.val+z.val = n
        · simp [same, active]
        · simp only [show 64*l.val+z.val < n+1 ↔ 64*l.val+z.val < n by lia]
    · simp only [toggle]
      split <;> simp only [Vector.getElem_set!_ne l.isLt lane, ih]
      all_goals simp only [show 64*l.val+z.val < n+1 ↔ 64*l.val+z.val < n by lia]

theorem state_ext {a b : KeccakState}
    (h : ∀ (l : Fin 25) (z : Fin 64), bit a[l.val] z = bit b[l.val] z) : a = b := by
  apply Vector.ext
  intro l hl
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  exact h ⟨l,hl⟩ ⟨z,hz⟩

theorem absorb_bits (a : KeccakState) (f : Nat → Bool) (l : Fin 25) (z : Fin 64) :
    bit (absorb a f)[l.val] z = (bit a[l.val] z).xor
      (if l.val < 17 then f (64*l.val+z.val) else false) := by
  rw [fold_bits]
  simp only [show 64*l.val+z.val < 1088 ↔ l.val < 17 by lia]

def step (m : Message) (r : Nat) (a : KeccakState) (b : Nat) :=
  keccakF1600 (absorb a (fun j => (padded m r)[r*b+j]!) r)

theorem init_eq (rate : Nat) (m : Message) : shakeInit rate m =
    let r := 8*rate
    ⟨(List.range ((padded m r).size/r)).foldl (step m r) (Vector.replicate 25 0), rate, 0⟩ := by
  unfold shakeInit step absorb padded toggle
  simp [List.forIn_pure_yield_eq_foldl, List.range_eq_range', ← apply_ite, Nat.mul_comm]

def laneByte (a : KeccakState) (j : Nat) : UInt8 :=
  (a[j/8]! >>> UInt64.ofNat (8*(j%8))).toUInt8

def firstBytes (a : KeccakState) (n : Nat) : Bytes :=
  ⟨Array.ofFn fun i : Fin n => laneByte a i.val⟩

@[simp] theorem firstBytes_size (a : KeccakState) (n : Nat) : (firstBytes a n).size = n := by
  simp [firstBytes, ByteArray.size]

def output (f : Nat → UInt8) (n : Nat) : Bytes :=
  ⟨Array.ofFn fun i : Fin n => f i.val⟩

private theorem output_push (f : Nat → UInt8) (n : Nat) :
    (output f n).push (f n) = output f (n+1) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [output, ByteArray.push]
  · intro j hj hk
    simp [output, ByteArray.push, Array.getElem_push]
    intro h
    congr 1
    simp [output] at hk
    lia

theorem squeeze_output (after : Nat → ShakeStream) (byte : Nat → UInt8) (len : Nat)
    (next : ∀ k < len, (after k).next = (byte k, after (k+1))) :
    ((after 0).squeeze len).1 = output byte len := by
  let advance := fun (v : ShakeStream × Bytes) (_ : Nat) =>
    (v.1.next.2, v.2.push v.1.next.1)
  have loop (n : Nat) (hn : n ≤ len) : (List.range n).foldl advance (after 0, ByteArray.empty) =
      (after n, output byte n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by lia)]
      simp only [advance, next n hn, output_push]
  simpa [ShakeStream.squeeze, List.forIn_pure_yield_eq_foldl, List.range_eq_range', advance]
    using congrArg Prod.snd (loop len le_rfl)

theorem squeeze_eq (a : KeccakState) (n : Nat) (hn : n ≤ 136) :
    (ShakeStream.squeeze ⟨a, 136, 0⟩ n).1 = firstBytes a n := by
  refine squeeze_output (fun c => ⟨a,136,c⟩) (laneByte a) n ?_
  intro k hk
  simp [ShakeStream.next, laneByte, show k ≠ 136 by lia]

theorem firstBytes_bits (a : KeccakState) (n t : Nat) (ht : t < 8*n) :
    (BytesToBits (firstBytes a n))[t]! = bit a[t/64]! (t%64) := by
  rw [get_bytesToBits _ _ (by simpa using ht),
    getElem!_pos _ _ (by rw [firstBytes_size]; lia)]
  simp only [firstBytes, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn, laneByte,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  change ((_ % 2^8).testBit (t%8)) = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hk : 8*(t/8%8) < UInt64.size := by change _ < 2^64; lia
  simp only [UInt64.toNat_ofNat_of_lt' hk, Nat.mod_eq_of_lt (by lia : 8*(t/8%8) < 64)]
  simp [Nat.mod_lt, bit, show t/8/8 = t/64 by lia, show 8*(t/8%8)+t%8 = t%64 by lia]

theorem padded_size (m : Message) {r : Nat} : (padded m r).size =
    m.size + 5 + ((r-(m.size+6)%r)%r) + 1 := by
  simp [padded, Nat.add_assoc]

private theorem pad_aux (m : Message) (zeros t : Nat) (ht : t < m.size+5+zeros+1) :
    (m ++ Array.replicate 5 true ++ Array.replicate zeros false ++ Array.replicate 1 true)[t]! =
      if t < m.size then m[t]! else decide (t < m.size+5 ∨ t+1 = m.size+5+zeros+1) := by
  rw [getElem!_pos (m ++ _ ++ _ ++ _) t (by simp only [Array.size_append, Array.size_replicate]; exact ht)]
  simp only [Array.getElem_append, Array.size_append, Array.size_replicate, Array.getElem_replicate]
  by_cases hm : t < m.size
  · simp [hm, show t < m.size+5 by lia, show t < m.size+5+zeros by lia]
  · by_cases hs : t < m.size+5
    · simp [hm, hs, show t < m.size+5+zeros by lia]
    · by_cases hf : t < m.size+5+zeros
      · simp [hm, hs, hf, show t ≠ m.size+5+zeros by lia]
      · simp [hm, hs, hf, show t+1 = m.size+5+zeros+1 by lia]

theorem padded_bit (m : Message) {r : Nat} (t : Nat) (ht : t < (padded m r).size) :
    (padded m r)[t]! = if t < m.size then m[t]! else
      decide (t < m.size+5 ∨ t+1 = (padded m r).size) := by
  rw [padded_size] at ht ⊢
  have h := pad_aux m _ t ht
  simpa only [padded, show Array.replicate 5 true = #[true,true,true,true,true] by decide,
    show Array.replicate 1 true = #[true] by decide, Array.size_append,
    show #[true,true,true,true,true].size = 5 from rfl, Nat.add_assoc, Nat.reduceAdd] using h

theorem read_append {α} [Inhabited α] (a b : Array α) (j : Nat)
    (hj : j < a.size+b.size) :
    (a ++ b)[j]! = if j < a.size then a[j]! else b[j-a.size]! := by
  rw [getElem!_pos (a ++ b) j (by simpa using hj), Array.getElem_append]
  by_cases h : j < a.size
  · simp [h]
  · simp only [h, ↓reduceDIte, ↓reduceIte, getElem!_pos b (j-a.size) (by lia)]

theorem bits_append (v w : Bytes) : BytesToBits (v ++ w) = BytesToBits v ++ BytesToBits w := by
  apply Array.ext
  · simp [size_bytesToBits, Nat.mul_add]
  · intro t ht ht'
    rw [Array.getElem_append]
    simp only [size_bytesToBits] at ht ht' ⊢
    have total : t < 8*(v.size+w.size) := by simpa using ht
    by_cases h : t < 8*v.size
    · simp only [h, ↓reduceDIte]
      simp [BytesToBits, getElem!_pos (v ++ w) (t/8) (by simp; lia),
        ByteArray.getElem_append_left (show t/8 < v.size by lia),
        show t/8 < v.size by lia]
    · simp only [h, ↓reduceDIte]
      simp [BytesToBits, getElem!_pos (v ++ w) (t/8) (by simp; lia),
        ByteArray.getElem_append_right (show v.size ≤ t/8 by lia),
        getElem!_pos w (t/8-v.size) (by lia), show (t-8*v.size)/8 = t/8-v.size by lia,
        show (t-8*v.size)%8 = t%8 by lia]

end MldsaGkr.Bridge.SignatureHash
