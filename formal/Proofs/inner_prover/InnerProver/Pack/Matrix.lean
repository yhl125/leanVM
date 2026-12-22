import InnerProver.Pack.Pins

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open PhysicalProducts (encode)
open PhysicalProducts (blocks low_ord)

abbrev Event := Option (BitVec 64)

theorem collect (n : Nat) (f : Nat → Event) (g : Nat → BitVec 64) (rank : Nat → Nat)
    (seed : rank 0 = 0)
    (step : ∀ j < n, (f j = none ∧ rank (j+1) = rank j) ∨
      (f j = some (g (rank j)) ∧ rank (j+1) = rank j+1)) :
    (List.range n).filterMap f = (List.range (rank n)).map g := by
  induction n with
  | zero => simp [seed]
  | succ n ih =>
    rw [List.range_succ,List.filterMap_append,ih (fun j hj => step j (by omega))]
    rcases step n (by omega) with ⟨e,a⟩|⟨e,a⟩
    · rw [a]; simp [e]
    · rw [a,List.range_succ,List.map_append]; simp [e]

theorem truncate (n k : Nat) (h : k ≤ n) (f : Nat → Event) (off : ∀ j, k ≤ j → j < n → f j = none) :
    (List.range n).filterMap f = (List.range k).filterMap f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have tail : (List.range n).filterMap (fun j => f (k+j)) = [] :=
    List.filterMap_eq_nil_iff.mpr (by intro j hj; have := List.mem_range.mp hj; exact off _ (by omega) (by omega))
  rw [List.range_add,List.filterMap_append,List.filterMap_map,
    show f ∘ (fun j => k+j) = (fun j => f (k+j)) from rfl,tail,List.append_nil]

variable {m : Nat} {g : Records.Stack (2^m)} {i : Fin (2^m)}
  {x : Signed} {p : Position} {d : Decoded} {w : Words}

def events (g : Records.Stack (2^m)) (i : Fin (2^m)) (t : PhysicalProducts.Table) :=
  (List.range t.size).filterMap (PhysicalProducts.emit g i t)

theorem matrix_value (h : RecordValues x w p d) (s : Fin 16) (f : Fin 256) :
    p.matrix[256*s.val+f.val]! < 2^23 := by
  let r : Fin 4 := ⟨s.val/4,by omega⟩
  let j : Fin 4 := ⟨s.val%4,by omega⟩
  have eq : 256*s.val = (4*r.val+j.val)*256 := by dsimp [r,j]; omega
  rw [eq,h.matrix.getA h.fips r j f]
  exact lt_trans (ZMod.val_lt _) (show q < 2^23 by decide)

def aWord (p : Position) (i : Fin (2^m)) (s : Fin 16) (j : Nat) :=
  encode p.matrix[256*s.val+j]! j s 1 i.val

namespace Layout

theorem ah_val (h : Layout g i x p d) (s : Fin 16) (j : Nat) (hj : j < 256) :
    bitValue (PhysicalProducts.ahBit g i (256*s.val+j)) 23 = p.matrix[256*s.val+j]! := by
  obtain ⟨_,v⟩ := h.values
  exact bit_of (fun b hb =>
    h.primary .ah _ b (show 256*s.val+j < 4096 by omega) hb) (matrix_value v s ⟨j,hj⟩)

theorem xa_event (h : Layout g i x p d) (s : Fin 16) (j : Nat) (hj : j < 336) :
    let u := xaCount (stream d.rho s) j
    PhysicalProducts.emit g i .xa (512*s.val+j) =
      if tested p s j < q ∧ u < 256 then some (aWord p i s u) else none := by
  intro u
  obtain ⟨_,v⟩ := h.values
  have e := h.xa_fields s j (by omega)
  let c := PhysicalProducts.xaBit g i (512*s.val+j)
  have val : bitValue c 23 = tested p s j := e.1
  have ord : MatrixRows.ord c = u := e.2.1
  have active : c 55 = decide (tested p s j < q ∧ u < 256) := e.2.2.1
  have low := low_ord c
  rw [ord] at low
  have hd : (512*s.val+j)/512 = s.val := by omega
  have hm : (512*s.val+j)%512 = j := by omega
  simp only [PhysicalProducts.emit,PhysicalProducts.Table.mask,hm,decide_eq_true hj,ite_true,hd]
  change (if c 55 then some (encode (bitValue c 23) (bitValue (fun b => c (23+b)) 8) s 1 i.val)
    else none) = _
  rw [active,val,← low]
  simp only [decide_eq_true_eq]
  split
  · next hit =>
    have lt := hit.1
    rw [tested,ite_eq_left hj] at lt
    have atHit : p.matrix[256*s.val+u]! = p.candidates[336*s.val+j]! := by
      rw [Nat.mul_comm 256]; exact v.matrix.hit s j hj lt hit.2
    rw [aWord,atHit,tested,ite_eq_left hj,Nat.mod_eq_of_lt hit.2]
  · rfl

theorem matrix_events (h : Layout g i x p d) : events g i .xa = events g i .ah := by
  obtain ⟨_,v⟩ := h.values
  unfold events
  rw [show PhysicalProducts.Table.xa.size = 16*512 from rfl,
    show PhysicalProducts.Table.ah.size = 16*256 from rfl,blocks,blocks]
  apply List.flatMap_congr
  intro s _
  let f := fun j => PhysicalProducts.emit g i .xa (512*s.val+j)
  let a := stream d.rho s
  let count := fun j => min 256 (xaCount a j)
  have last : count 336 = 256 := min_eq_left (v.fips.matrix ⟨s.val/4,by omega⟩ ⟨s.val%4,by omega⟩)
  rw [truncate 512 336 (by decide) f (by
    intro j lo hi
    simp [f,PhysicalProducts.emit,PhysicalProducts.Table.mask,
      Nat.mod_eq_of_lt hi,Nat.not_lt.mpr lo])]
  rw [collect 336 f (aWord p i s) count (by rfl) ?_,last]
  · symm
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro j hj
    have lt := List.mem_range.mp hj
    simp only [PhysicalProducts.emit,PhysicalProducts.Table.mask,ite_true,h.ah_val _ _ lt,
      show (256*s.val+j)/256 = s.val by omega,show (256*s.val+j)%256 = j by omega,aWord]
  intro j hj
  have next : xaCount a (j+1) = xaCount a j + (decide (tested p s j < q)).toNat := v.matrix.next s j
  have event : f j = if tested p s j < q ∧ xaCount a j < 256 then some (aWord p i s (xaCount a j))
      else none := h.xa_event s j hj
  unfold count
  rw [event,next]
  by_cases early : xaCount a j < 256
  · by_cases hit : tested p s j < q
    · right
      rw [ite_eq_left ⟨hit,early⟩,min_eq_right early.le,decide_eq_true hit,Bool.toNat_true]
      exact ⟨rfl,by omega⟩
    · left; simp [hit]
  · left
    rw [ite_eq_right (by omega)]
    exact ⟨rfl,by omega⟩

end Layout

end MldsaGkr.Prover.Pack
