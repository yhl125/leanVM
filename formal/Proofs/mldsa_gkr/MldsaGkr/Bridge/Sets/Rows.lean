import MldsaGkr.Bridge.Sets.Streams

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Rows Rows.Parametric

variable (p : Params) (v : View)

abbrev matrixOn (s u : Nat) :=
  let col := xa p v s u
  port "em" ((MatrixAccept col).read col 32).2 = [true]

abbrev ballOn (u : Nat) :=
  let col := sc p v u
  port "eff" ((challenge p col).read col 14).2 = [true]

def rank (u : Nat) := word (sc p v u) 8 6
def sampleByte (u : Nat) := word (sc p v u) 0 8
def signBit (r : Nat) := (ballByte p v (r/8)).toNat.testBit (r%8)

structure Samplers : Prop where
  matrix : ∀ (r : Fin p.k) (j : Fin p.l),
    Squeeze p v (fun b => 8*stream p r j+b) 6 (stream p r j) 168 (seed p v r j)
  ball : Squeeze p v (fun b => SignatureHash.slot (ballStart p+b)) 2 (streams p+3) 136 (ct p v)
  candidates : ∀ s < streams p, ∀ u < 336,
    word (xa p v s u) 0 23 = MatrixRows.candidate (triple p v s u)
  matrixRows : ∀ s < pickSet p 32 64, ∀ u < 512, let col := xa p v s u
    (MatrixAccept col).accepts (wires col 32 33) (fun _ => True)
  reset : ∀ s < streams p, wires (xa p v s 0) 23 9 = bits 0 9
  link : ∀ s < streams p, ∀ u < 511, let col := xa p v s u
    wires (xa p v s (u+1)) 23 9 = port "nxt" ((MatrixAccept col).read col 32).2
  bytes : ∀ u < 264, sampleByte p v u = (ballByte p v (8+u)).toNat
  challengeRows : ∀ u < 512, let col := sc p v u
    (challenge p col).accepts (wires col 14 (rankWidth p)) (fun _ => True)
  start : wires (sc p v 0) 8 6 = bits 0 6
  step : ∀ u < 263, let col := sc p v u
    wires (sc p v (u+1)) 8 6 = port "nxt" ((challenge p col).read col 14).2
  signs : ∀ r < p.τ, sj p v r 8 = signBit p v r
  sparse : ∀ r < 64, ∀ k, sparseOK p r (sj p v r) k (sb p v r k)
  zero : ∀ k, current (sb p v 0 k) = (false,false)
  update : ∀ r < p.τ, ∀ k, current (sb p v (r+1) k) =
    Rows.Parametric.next p r (sj p v r) k (sb p v r k)

def hintByte (s : Fin 128) (offset : Nat) := UInt8.ofNat (word (hd p v s) offset 8)
def hintCircuit (s : Fin 128) :=
  hintRow p (hints p v) s (hintByte p v s 0) (hintByte p v s 8)
def tag (s : Fin 128) := entry ((hintCircuit p v s).read (hd p v s) 16).2

-- Both limbs are gathered from the shared endpoints, the public index and the two byte columns.
def packet (s : Fin 128) :=
  wires (he p v) 0 (8*p.k) ++ bits s.val 8 ++ [decide (s.val ≠ 0)] ++
    wires (hd p v s) 0 8 ++ wires (hd p v s) 8 8

def limb (xs : List Bool) (offset : Nat) : Limb :=
  ⟨word (fun i => xs[i]?.getD false) offset 64, word_lt ..⟩

structure HintPins : Prop where
  endpoints : wires (he p v) 0 (8*p.k) =
    (List.range p.k).flatMap fun i => endWires p (hints p v) (i+1)
  endRow : (ends p (hints p v)).accepts
    (wires (he p v) (8*p.k) (pickSet p 44 61)) (fun _ => True)
  bytes : ∀ s : Fin 128, s.val < p.ω →
    hintByte p v s 0 = (hints p v)[s.val]! ∧
    hintByte p v s 8 = if s.val = 0 then 0 else (hints p v)[s.val-1]!
  rows : ∀ s, (hintCircuit p v s).accepts (wires (hd p v s) 16 (16*p.k+1)) (fun _ => True)

def responsePort (i j : Nat) :=
  let col := zd p v (256*i+j)
  port "zc" ((response p col).read col 20).2

def digit (i j : Nat) :=
  let col := rd p v (256*i+j)
  value (port "digit" ((rounding col).read col 48).2)

def flags : p.Hint := Vector.ofFn fun r => Vector.ofFn fun j => rd p v (256*r.val+j.val) 23
def digits : IntPolyVec p.k := Vector.ofFn fun r => Vector.ofFn fun j => (digit p v r.val j.val : Int)

structure RecordPins : Prop where
  responses : ∀ i < 8, ∀ j < n, let col := zd p v (256*i+j)
    (response p col).accepts (wires col 20 (pickSet p 103 102)) (fun _ => True)
  packed : ∀ i < p.l, ∀ j < n, ∀ b < 20, zd p v (256*i+j) b = packedZ p (body p v) i j b
  roundingRows : ∀ r < 8, ∀ j < n, let col := rd p v (256*r+j)
    (rounding col).accepts (wires col 48 105) (fun _ => True)
  highBits : ∀ r < p.k, ∀ j < n, ∀ b < 4,
    (BytesToBits (high p v))[4*(256*r+j)+b]! = (digit p v r j).testBit b

variable {p v}

theorem allocation (hp : Wide p) :
    p.k*p.l ≤ pickSet p 32 64 ∧ p.τ < 64 ∧ p.l ≤ 8 ∧ p.k ≤ 8 := by
  rcases hp with rfl|rfl <;> decide

theorem inspected {c : Circuit Bool} {col : Col} {s w : Nat}
    (ok : c.accepts (wires col s w) (fun _ => True)) :
    c.accepts (wires col s w) (fun ps => (c.read col s).2 = ps) := by
  rw [exact_aux]
  exact ⟨((exact_aux _ _ _).mp ok).1, assigned ok⟩

theorem hint_packet (hp : Wide p) (h : HintPins p v) (s : Fin 128) :
    packetOK (packetBits p (hints p v) s (hintByte p v s 0) (hintByte p v s 8))
      (limb (packet p v s) 0) (limb (packet p v s) 64) := by
  let xs := packet p v s
  have eq : xs = packetBits p (hints p v) s (hintByte p v s 0) (hintByte p v s 8) := by
    have get (b : Nat) : (hintByte p v s b).toNat = word (hd p v s) b 8 :=
      UInt8.toNat_ofNat_of_lt' (word_lt ..)
    simp only [xs,packet,packetBits,h.endpoints,get,word_bits (hd p v s)]
  rw [← eq]
  have len := (packet_length p hp (hints p v) s (hintByte p v s 0) (hintByte p v s 8)).2
  rw [← eq] at len
  have le : xs.length ≤ 128 := by split at len <;> omega
  let read := fun i : Nat => xs[i]?.getD false
  change bits (word read 0 64) 64 ++ bits (word read 64 64) 64 =
    xs ++ List.replicate (128-xs.length) false
  rw [← word_bits, ← word_bits]
  apply List.ext_getElem
  · simp [wires]; omega
  · intro i hi hj
    rw [List.getElem_append, List.getElem_append]
    simp only [wires,List.length_map,List.length_range,List.getElem_map,List.getElem_range,
      Nat.zero_add,read]
    split_ifs
    · exact congrArg (fun x => Option.getD x false) (List.getElem?_eq_getElem (by assumption : i < xs.length))
    · rw [List.getElem?_eq_none (by omega : xs.length ≤ i), List.getElem_replicate]
      rfl
    · rw [Nat.add_sub_of_le (by omega : 64 ≤ i)]
      exact congrArg (fun x => Option.getD x false) (List.getElem?_eq_getElem (by assumption : i < xs.length))
    · rw [Nat.add_sub_of_le (by omega : 64 ≤ i), List.getElem?_eq_none (by omega : xs.length ≤ i),
        List.getElem_replicate]
      rfl

theorem port_witness {c : Circuit Bool} {col : Col} {s w : Nat}
    (ok : c.accepts (wires col s w) (fun _ => True)) {α : Type} (f : Ports Bool → α) :
    ∃ aux, c.accepts aux (fun ps => f (c.read col s).2 = f ps) := by
  obtain ⟨cs,ps,read,zero,eq⟩ := inspected ok
  exact ⟨_,cs,ps,read,zero,congrArg f eq⟩

theorem slot_ok (hp : Wide p) (h : HintPins p v) (s : Fin 128) :
    Slot p (hints p v) s (tag p v s) := by
  unfold Slot
  refine ⟨hintByte p v s 0,hintByte p v s 8,?_,?_,?_⟩
  · with_reducible exact h.bytes s
  · with_reducible exact ⟨limb (packet p v s) 0,limb (packet p v s) 64,hint_packet hp h s⟩
  · unfold tag hintCircuit
    exact port_witness (h.rows s) entry

end MldsaGkr.Bridge.Sets
