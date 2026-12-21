import MldsaGkr.Bridge.Sets.Rows
import MldsaGkr.Reduction.LinearConsistency.Layout

namespace MldsaGkr.Reduction.Sets
open Bridge.Sets
open Bridge.ConstraintWiring (Pointwise Family accepts_of_pointwise)
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Rows Rows.Parametric

variable (p : Params) (v : View)

-- The endpoint columns are shared with all 128 hint rows.
def endpointView (j : Nat) :=
  if 0 < j ∧ j ≤ p.k then wires (he p v) (8*(j-1)) 8 else endWires p (hints p v) j

def hintProgram (s : Fin 128) :=
  (hintWords p (endpointView p v) (wires (hd p v s) 0 8) (wires (hd p v s) 8 8)
    (bits s.val 8) (decide (s.val ≠ 0))).allocate (hintMask p)

-- The two tables without local checks supply the shared index and the matrix output.
structure Cubes : Prop where
  rdRows : ∀ r < 8, ∀ j < 256, let a := rd p v (256*r+j)
    Pointwise (rounding a) (wires a 48 105)
  zdRows : ∀ i < 8, ∀ j < 256, let a := zd p v (256*i+j)
    Pointwise (response p a) (wires a 20 (pickSet p 103 102))
  xaRows : ∀ s < pickSet p 32 64, ∀ u < 512, let a := xa p v s u
    Pointwise (MatrixAccept a) (wires a 32 33)
  scRows : ∀ u < 512, let a := sc p v u
    Pointwise (challenge p a) (wires a 14 (rankWidth p))
  sbRows : ∀ r < 64, ∀ k, let a := shared 11 (sj p v r) (sb p v r k)
    Pointwise (SparseBall a (sparsePublic p r k)) (wires a 13 11)
  hdRows : ∀ s, Pointwise (hintProgram p v s) (wires (hd p v s) 16 (16*p.k+1))
  heRows : Pointwise ((endWords p (endpointView p v)).allocate (endMask p))
    (wires (he p v) (8*p.k) (pickSet p 44 61))

def CopyBits (xs ys : List Bool) : Prop :=
  xs.length = ys.length ∧ ∀ b < xs.length, (xs[b]! ^^ ys[b]!) = false

private theorem from_xor {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem copied_bits {xs ys : List Bool} (h : CopyBits xs ys) : xs = ys := by
  apply List.ext_getElem h.1
  intro b hb hc
  have e := h.2 b hb
  rw [getElem!_pos xs b hb,getElem!_pos ys b hc] at e
  exact from_xor e

-- Individual XOR equations, before batching. Each family uses its own live range.
def pins : Family → Prop
  | .responseBits => ∀ i < p.l, ∀ j < 256, ∀ b < 20,
      (zd p v (256*i+j) b ^^ packedZ p (body p v) i j b) = false
  | .highBits => ∀ r < p.k, ∀ j < 256, ∀ b < 4,
      ((BytesToBits (high p v))[4*(256*r+j)+b]! ^^ (Bridge.Sets.digit p v r j).testBit b) = false
  | .matrixCandidate => ∀ s < streams p, ∀ u < 336, ∀ b < 23,
      (xa p v s u b ^^ (Bridge.MatrixRows.candidate (triple p v s u)).testBit b) = false
  | .matrixCounter => ∀ s < streams p, ∀ u < 512, CopyBits (wires (xa p v s u) 23 9)
      (if u = 0 then bits 0 9 else
        let a := xa p v s (u-1)
        port "nxt" ((MatrixAccept a).read a 32).2)
  | .challengeByte => ∀ u < 264, ∀ b < 8,
      (sc p v u b ^^ (ballByte p v (8+u)).toNat.testBit b) = false
  | .challengeCounter => ∀ u < 512, CopyBits (wires (sc p v u) 8 6)
      (if u = 0 then bits 0 6 else
        let a := sc p v (u-1)
        port "nxt" ((challenge p a).read a 14).2)
  | .signBit => ∀ r < p.τ, (sj p v r 8 ^^ signBit p v r) = false
  | .challengeRecurrence => ∀ r ≤ p.τ, ∀ k,
      let a := current (sb p v r k)
      let d := if r = 0 then (false,false) else
        Rows.Parametric.next p (r-1) (sj p v (r-1)) k (sb p v (r-1) k)
      (a.1 ^^ d.1) = false ∧ (a.2 ^^ d.2) = false
  | .hintIndex => ∀ s : Fin 128, s.val < p.ω →
      CopyBits (wires (hd p v s) 0 8) (bits (hints p v)[s.val]!.toNat 8) ∧
      CopyBits (wires (hd p v s) 8 8)
        (if s.val = 0 then bits 0 8 else wires (hd p v ⟨s.val-1,by omega⟩) 0 8)
  | .hintEndpoint => ∀ j < p.k, CopyBits (wires (he p v) (8*j) 8) (endWires p (hints p v) (j+1))
  | .messagePrefix => ∀ b < 320, (bitAt v (pickSet p 3211776 5559808+b) ^^
      (if 16 ≤ b ∧ b < 272 then bitAt v (pickSet p 4060160 6690816+(b-16)) else false)) = false

def LinearBits := ∀ f, pins p v f

variable {p v}

theorem record (c : Cubes p v) (w : LinearBits p v) : RecordPins p v := by
  refine ⟨fun i hi j hj => accepts_of_pointwise _ _ (c.zdRows i hi j hj),?_,
    fun i hi j hj => accepts_of_pointwise _ _ (c.rdRows i hi j hj),?_⟩
  · exact fun i hi j hj b hb => from_xor (w .responseBits i hi j hj b hb)
  · exact fun r hr j hj b hb => from_xor (w .highBits r hr j hj b hb)

theorem endpoint_eq (w : LinearBits p v) : endpointView p v = endWires p (hints p v) := by
  funext j
  unfold endpointView
  split
  · rename_i hj
    obtain _|j := j
    · omega
    exact copied_bits (w .hintEndpoint j (by omega))
  · rfl

theorem hint_program (w : LinearBits p v) (s : Fin 128) : hintProgram p v s = hintCircuit p v s := by
  have get (b : Nat) : (hintByte p v s b).toNat = word (hd p v s) b 8 :=
    UInt8.toNat_ofNat_of_lt' (word_lt ..)
  simp only [hintProgram,endpoint_eq w,hintCircuit,hintRow,get,word_bits]

theorem hint_pins (c : Cubes p v) (w : LinearBits p v) : HintPins p v := by
  constructor
  · have join (k : Nat) : wires (he p v) 0 (8*k) =
        (List.range k).flatMap (fun j => wires (he p v) (8*j) 8) := by
      induction k with
      | zero => simp [wires]
      | succ k ih =>
        rw [List.range_succ,List.flatMap_append,← ih]
        simp [wires,Nat.mul_succ,List.range_add,List.map_map,Function.comp_def]
    rw [join]
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    exact List.map_congr_left fun j hj => copied_bits (w .hintEndpoint j (List.mem_range.mp hj))
  · have h := c.heRows
    rw [endpoint_eq w] at h
    exact accepts_of_pointwise _ _ h
  · intro s hs
    have get (t : Fin 128) (ht : t.val < p.ω) := copied_bits (w .hintIndex t ht).1
    have read (b : Nat) (y : UInt8) (e : wires (hd p v s) b 8 = bits y.toNat 8) :
        hintByte p v s b = y := by
      rw [hintByte,copied e,Nat.mod_eq_of_lt y.toNat_lt,UInt8.ofNat_toNat]
    refine ⟨read 0 _ (get s hs),read 8 _ ?_⟩
    rw [copied_bits (w .hintIndex s hs).2]
    split
    · rfl
    · exact get ⟨s.val-1,by omega⟩ (by dsimp; omega)
  · intro s
    rw [← hint_program w]
    exact accepts_of_pointwise _ _ (c.hdRows s)

theorem format (w : LinearBits p v) :
    muTail p v = IntegerToBytes 0 1 ++ IntegerToBytes 0 1 ++ message p v := by
  have len : (IntegerToBytes 0 1 ++ IntegerToBytes 0 1).size = 2 := by simp [IntegerToBytes,ByteArray.size]
  have zero : ∀ i : Fin 16, (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1))[i.val]! = false :=
    by
      have e : IntegerToBytes 0 1 = ⟨#[0]⟩ := by
        apply ByteArray.ext
        apply Array.ext <;> simp [IntegerToBytes]
      rw [e]
      intro i
      rw [get_bytesToBits _ _ (by simp [ByteArray.size])]
      have b : i.val/8 = 0 ∨ i.val/8 = 1 := by omega
      rcases b with h|h <;> rw [h] <;> exact Nat.zero_testBit _
  apply bytesToBits_injective
  · rw [ByteArray.size_append,len,(lengths p v).2.1]
    simp [muTail,raw]
  intro b hb
  simp only [muTail,raw,size_bytesFromBits] at hb
  rw [muTail,raw,bytesFromBits_bits _ _ _ hb,Bridge.SignatureHash.bits_append,Bridge.SignatureHash.read_append _ _ _
    (by rw [size_bytesToBits,len,size_bytesToBits,(lengths p v).2.1]; omega)]
  rw [size_bytesToBits,len]
  have h := from_xor (w .messagePrefix b (by omega))
  rw [h]
  split
  · rw [ite_eq_right (by omega : ¬b < 8*2),message,raw,bytesFromBits_bits _ _ _ (by omega)]
  · rw [ite_eq_left (by omega : b < 8*2)]
    exact (zero ⟨b,by omega⟩).symm

private theorem read_bits {a : Col} {x d : Nat} (bound : x < 2^d)
    (eq : ∀ b < d, a b = x.testBit b) : word a 0 d = x := by
  rw [word,← bitValue_of_testBit x d bound]
  apply bitValue_congr
  simpa only [Nat.zero_add] using eq

theorem samplers (c : Cubes p v) (w : LinearBits p v)
    (mat : ∀ (r : Fin p.k) (j : Fin p.l),
      Squeeze p v (fun b => 8*stream p r j+b) 6 (stream p r j) 168 (seed p v r j))
    (ball : Squeeze p v (fun b => Bridge.SignatureHash.slot (ballStart p+b)) 2 (streams p+3) 136 (ct p v)) :
    Samplers p v := by
  have recu (r : Nat) (hr : r ≤ p.τ) (k : Fin 256) := w .challengeRecurrence r hr k
  refine ⟨mat,ball,?_,
    fun s hs u hu => accepts_of_pointwise _ _ (c.xaRows s hs u hu),?_,?_,?_,
    fun u hu => accepts_of_pointwise _ _ (c.scRows u hu),?_,?_,?_,
    fun r hr k => accepts_of_pointwise _ _ (c.sbRows r hr k),?_,?_⟩
  · intro s hs u hu
    apply read_bits
    · unfold Bridge.MatrixRows.candidate
      have := (triple p v s u).1.toNat_lt
      have := (triple p v s u).2.1.toNat_lt
      omega
    exact fun b hb => from_xor (w .matrixCandidate s hs u hu b hb)
  · exact fun s hs => copied_bits (w .matrixCounter s hs 0 (by decide))
  · intro s hs u hu
    simpa only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] using
      copied_bits (w .matrixCounter s hs (u+1) (by omega))
  · exact fun u hu => read_bits (ballByte p v (8+u)).toNat_lt fun b hb =>
      from_xor (w .challengeByte u hu b hb)
  · exact copied_bits (w .challengeCounter 0 (by decide))
  · intro u hu
    simpa only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] using
      copied_bits (w .challengeCounter (u+1) (by omega))
  · exact fun r hr => from_xor (w .signBit r hr)
  · intro k
    exact Prod.ext (from_xor (recu 0 (Nat.zero_le _) k).1)
      (from_xor (recu 0 (Nat.zero_le _) k).2)
  · intro r hr k
    exact Prod.ext (from_xor (recu (r+1) hr k).1)
      (from_xor (recu (r+1) hr k).2)

end MldsaGkr.Reduction.Sets
