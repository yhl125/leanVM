import InnerProver.Pack.Block

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows
def atBit (a : Words) (k : Nat) : Bool := lsb (k%64) a[k/64]!

def combine (merge : Bool) (old new : Bool) := (merge && old) || new

structure Change (a b : Words) (lo hi : Nat) : Prop where
  size : b.size = a.size
  keep : ∀ k, k < 64*a.size → (k < lo ∨ hi ≤ k) → atBit b k = atBit a k

structure Segment (a b : Words) (off len : Nat) (merge : Bool) (val : Nat → Bool) : Prop
    extends Change a b off (off+len) where
  read : ∀ j < len, atBit b (off+j) = combine merge (atBit a (off+j)) (val j)

theorem set_full (a : Words) (off : Nat) (v : UInt64) (ha : off%64 = 0) (hb : off < 64*a.size) :
    Segment a (a.set! (off/64) v) off 64 false (fun j => lsb j v) := by
  rw [Array.set!_eq_setIfInBounds]
  refine ⟨⟨by simp,?_⟩,?_⟩
  · intro k hk hu
    rw [atBit,atBit,set_read _ _ _ _ (by omega),ite_eq_right (by omega)]
  · intro j hj
    rw [atBit,set_read _ _ _ _ (by omega),ite_eq_left (by omega),
      show (off+j)%64 = j by omega]
    rfl

def addBits (a : Words) (off : Nat) (v : UInt64) :=
  a.set! (off/64) (a[off/64]! ||| (v <<< (off%64).toUInt64))

theorem set_part (a : Words) (off len : Nat) (v : UInt64) (ha : off%64+len ≤ 64)
    (hb : off < 64*a.size) (hz : ∀ j < 64, len ≤ j → lsb j v = false) :
    Segment a (addBits a off v) off len true (fun j => lsb j v) := by
  rw [addBits,Array.set!_eq_setIfInBounds]
  refine ⟨⟨by simp,?_⟩,?_⟩
  · intro k hk hu
    rw [atBit,atBit,set_read _ _ _ _ (by omega)]
    split
    · next e =>
      rw [lsb_or,lsb_shift (by omega) (by omega),e]
      by_cases h : off%64 ≤ k%64
      · rw [hz _ (by omega) (by omega)]; simp
      · simp [h]
    · rfl
  · intro j hj
    rw [atBit,atBit,set_read _ _ _ _ (by omega),ite_eq_left (by omega),
      lsb_or,lsb_shift (by omega) (by omega),show (off+j)%64 = off%64+j by omega,
      show (off+j)/64 = off/64 by omega,Nat.add_sub_cancel_left,decide_eq_true (by omega)]
    simp [combine]

theorem byte_set (a : Words) (base : Nat) (bytes : Array UInt8)
    (h : base%64 = 0) (fit : base+8*bytes.size ≤ 64*a.size) :
    let w := putBytes a base bytes
    Segment a w base (8*bytes.size) true (fun j => bytes[j/8]!.toNat.testBit (j%8)) := by
  let f := fun (w : Words) (i : Nat) => w.set! (base/64+i/8)
    (w[base/64+i/8]! ||| (bytes[i]!.toUInt64 <<< (8*(i%8)).toUInt64))
  have eq : putBytes a base bytes = (List.range' 0 bytes.size).foldl f a := by
    have sz : ([:bytes.size] : Std.Legacy.Range).size = bytes.size := by simp
    simp only [putBytes, Std.Legacy.Range.forIn_eq_forIn_range',sz,List.forIn_pure_yield_eq_foldl]
    rfl
  rw [eq]
  let P (k : Nat) (w : Words) := Segment a w base (8*k) true
    (fun j => bytes[j/8]!.toNat.testBit (j%8))
  apply loop (n:=bytes.size) 0 a P
  · exact ⟨⟨rfl,fun _ _ _ => rfl⟩,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  intro i w hw
  rw [Nat.zero_add]
  have upd : f w i.val = addBits w (base+8*i.val) bytes[i.val]!.toUInt64 := by
    rw [addBits,show (base+8*i.val)/64 = base/64+i.val/8 by omega,
      show (base+8*i.val)%64 = 8*(i.val%8) by omega]
  rw [upd]
  have size := hw.size
  have step := set_part w (base+8*i.val) 8 bytes[i.val]!.toUInt64 (by omega) (by omega)
    (fun j _ hj => by
      rw [lsb,UInt8.toNat_toUInt64]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le bytes[i.val]!.toNat_lt
        (Nat.pow_le_pow_right (by decide) hj)))
  refine ⟨⟨step.size.trans size,fun k hk hu =>
    (step.keep k (by omega) (by omega)).trans (hw.keep k hk (by omega))⟩,?_⟩
  intro j hj
  by_cases prev : j < 8*i.val
  · exact (step.keep _ (by omega) (.inl (by omega))).trans (hw.read _ prev)
  · have e := step.read (j%8) (by omega)
    rw [show base+8*i.val+j%8 = base+j by omega,hw.keep _ (by omega) (.inr (by omega)),
      lsb,UInt8.toNat_toUInt64] at e
    rw [show j/8 = i.val by omega]; exact e

end MldsaGkr.Prover.Pack
