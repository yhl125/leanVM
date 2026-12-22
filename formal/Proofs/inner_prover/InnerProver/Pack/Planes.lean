import InnerProver.Pack.Gates

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

@[simp] theorem lsb_zero (j : Nat) : lsb j 0 = false := by simp [lsb]

@[simp] theorem lsb_or (j : Nat) (a b : UInt64) :
    lsb j (a ||| b) = (lsb j a || lsb j b) := by
  simp [lsb,UInt64.toNat_or,Nat.testBit_or]

@[simp] theorem lsb_and (j : Nat) (a b : UInt64) :
    lsb j (a &&& b) = (lsb j a && lsb j b) := by
  simp [lsb,UInt64.toNat_and,Nat.testBit_and]

theorem lsb_shift {i j : Nat} (hi : i < 64) (hj : j < 64) (v : UInt64) :
    lsb i (v <<< j.toUInt64) = (decide (j ≤ i) && lsb (i-j) v) := by
  change ((v <<< UInt64.ofNat j).toNat.testBit i) = _
  rw [UInt64.toNat_shiftLeft,UInt64.toNat_ofNat_of_lt' (by change j < 2^64; omega),
    Nat.mod_eq_of_lt hj,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,decide_eq_true hi,Bool.true_and]
  rfl

theorem lsb_one (i : Nat) : lsb i 1 = decide (i = 0) := by
  change Nat.testBit 1 i = _
  cases i with
  | zero => rfl
  | succ i => rw [Nat.testBit_lt_two_pow (by exact Nat.one_lt_two_pow (by omega))]; simp

private def inject (x b j : Nat) :=
  ((x.toUInt64 >>> b.toUInt64) &&& 1) <<< j.toUInt64

private theorem inject_bit {b j i : Nat} (hb : b < 64) (hj : j < 64) (hi : i < 64) (x : Nat) :
    lsb i (inject x b j) = if i = j then x.testBit b else false := by
  rw [inject,lsb_shift hi hj,lsb_and,lsb_one]
  by_cases e : i = j
  · subst i
    change (decide (j ≤ j) && ((UInt64.ofNat x >>> UInt64.ofNat b).toNat.testBit (j-j) &&
      decide (j-j = 0))) = _
    rw [UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' (n:=b) (by change b < 2^64; omega),
      Nat.mod_eq_of_lt hb,Nat.testBit_shiftRight]
    change (decide (j ≤ j) && ((x % 2^64).testBit (b+(j-j)) && _)) = _
    rw [Nat.testBit_mod_two_pow]
    simp [hb]
  · by_cases l : j < i
    · simp [e,show i-j ≠ 0 by omega]
    · simp [e,show ¬j ≤ i by omega]

private def addLane (x j width : Nat) (a : Words) :=
  (List.range' 0 width).foldl (fun v b => v.set! b (v[b]! ||| inject x b j)) a

private theorem addLane_eq (x j width : Nat) (a : Words) (ha : a.size = width) :
    (addLane x j width a).size = width ∧
    ∀ b < width, (addLane x j width a)[b]! = (a[b]! ||| inject x b j) := by
  let P (k : Nat) (v : Words) := v.size = width ∧
    ∀ b < width, v[b]! = if b < k then a[b]! ||| inject x b j else a[b]!
  suffices P width (addLane x j width a) from
    ⟨this.1,fun b hb => (this.2 b hb).trans (ite_eq_left hb)⟩
  apply loop (n:=width) 0 a P
  · simp [P,ha]
  intro k v hv
  simp only [P,Nat.zero_add,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,hv.1,true_and]
  intro b hb
  rw [set_read _ _ _ _ (by rw [hv.1]; exact hb),hv.2 b hb,hv.2 _ k.isLt,ite_eq_right (lt_irrefl _)]
  split_ifs <;> first | omega | rfl | congr 2

theorem planes_eq (xs : Poly) (first width : Nat) (hw : width ≤ 64) :
    let a := planes xs first width
    a.size = width ∧ ∀ b < width, ∀ j < min 64 (xs.size-first),
      lsb j a[b]! = xs[first+j]!.testBit b := by
  let len := min 64 (xs.size-first)
  let f := fun a j => addLane xs[first+j]! j width a
  have eq : planes xs first width = (List.range' 0 len).foldl f (Array.replicate width 0) := by
    have size (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
    simp only [planes,Std.Legacy.Range.forIn_eq_forIn_range',size,List.forIn_pure_yield_eq_foldl,
      pure_bind]
    rfl
  let P (k : Nat) (a : Words) := a.size = width ∧ ∀ b < width, ∀ i < 64, lsb i a[b]! =
    if i < k then xs[first+i]!.testBit b else false
  rw [eq]
  suffices P len ((List.range' 0 len).foldl f (Array.replicate width 0)) from
    ⟨this.1,fun b hb j hj => (this.2 b hb j (by omega)).trans (ite_eq_left hj)⟩
  apply loop (n:=len) 0 _ P
  · refine ⟨Array.size_replicate ..,fun b hb i _ => ?_⟩
    simp [getElem!_pos,hb]
  intro j v hv
  have hj : j.val < 64 := lt_of_lt_of_le j.isLt (min_le_left ..)
  rw [Nat.zero_add]
  obtain ⟨h,e⟩ := addLane_eq xs[first+j.val]! j.val width v hv.1
  refine ⟨h,fun b hb i hi => ?_⟩
  rw [e b hb,lsb_or,hv.2 b hb i hi,inject_bit (by omega) hj hi]
  by_cases t : i = j.val
  · simp [t]
  · simp [t,show i < j.val+1 ↔ i < j.val by omega]

end MldsaGkr.Prover.Pack
