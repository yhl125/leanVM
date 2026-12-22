import InnerProver.Sponge.Heads

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.StatementTree Values

abbrev Tables := Array Words × Array Digest
def size (n : Nat) := 2^depth n

theorem size_eq (n : Nat) : size n = (shape n).size := Shape.pow_depth (shape n)

def empty (n : Nat) : Tables :=
  (Array.emptyWithCapacity (size n), Array.replicate (size n) (Vector.replicate 32 0))

def leafCall (n i : Nat) (x : Signed) (w : Words) :=
  call w 20 (leaf (decide (i < n)) i (record x))

def addRow {n : Nat} (b : Batch n) (a : Tables) (i : Nat) : Option Tables := do
  let w ← pack (row b i)
  let v := leafCall n i (row b i) w
  return (a.1.push v.1, a.2.push (digestHead v.2))

def parent (n : Nat) (heap : Array Digest) (i : Nat) :=
  if i == 0 then header n (depth n) heap[1]! else node heap[2*i]! heap[2*i+1]!

def setRow (n : Nat) (a : Tables) (i : Nat) : Tables :=
  let v := call a.1[i]! 21 (parent n a.2 i)
  (a.1.set! i v.1, a.2.set! i (digestHead v.2))

def reverseStep (n : Nat) (a : Tables) (j : Nat) := setRow n a (size n-1-j)

def collect {n : Nat} (b : Batch n) :=
  (List.range' 0 (size n)).foldlM (addRow b) (empty n)

def fill (n : Nat) (a : Tables) :=
  (List.range' 0 (size n)).foldl (reverseStep n) a

def transpose (n : Nat) (a : Tables) : WordStack n :=
  fun i => (a.1[i.val%size n]!.getD (i.val/size n) 0).toBitVec

-- Only the record packer can fail inside the two loops.
theorem build_eq (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (b : Batch n) :
    buildStack n b = (collect b).map (fun a => transpose n (fill n a)) := by
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  simp only [buildStack, Std.Legacy.Range.forIn_eq_forIn_range', length,decide_eq_true lo,
    decide_eq_true hi,Bool.and_self,guard,↓reduceIte,pure_bind]
  rw [option_forIn _ _ _ (addRow b)]
  · change (collect b >>= _) = _
    cases h : collect b with
    | none => rfl
    | some a =>
      rw [Option.bind_eq_bind, Option.bind_some]
      rw [pure_forIn _ _ _ (reverseStep n)]
      · rfl
      intro j v
      dsimp only [reverseStep,setRow,parent,size,call]
      cases sponge v.1[2^depth n-1-j]! 21 31 1 (parent n v.2 (2^depth n-1-j))
      rfl
  · intro i v
    unfold addRow row
    cases pack (if h : i < n then b ⟨i,h⟩ else padding) with
    | none => rfl
    | some w =>
      simp only [Option.bind_eq_bind,Option.bind_some,leafCall,call]
      rw [show start 20 = 20 by rfl,show count 20 = 11 by rfl]
      generalize sponge _ _ _ _ _ = q
      cases q
      rfl

structure Placed {n : Nat} (b : Batch n) (k pending : Nat) (a : Tables) : Prop where
  rows : a.1.size = k
  heap : a.2.size = size n+k
  get : ∀ i < k, ∃ w, pack (row b i) = some w ∧
    let u := leafCall n i (row b i) w
    a.2[size n+i]! = digestHead u.2 ∧
      if pending ≤ i then
        let v := call u.1 21 (parent n a.2 i)
        a.1[i]! = v.1 ∧ a.2[i]! = digestHead v.2
      else a.1[i]! = u.1

theorem start_rows {n : Nat} (b : Batch n) : Placed b 0 (size n) (empty n) :=
  ⟨rfl,Array.size_replicate,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem add_one {n : Nat} {b : Batch n} {a y : Tables} (i : Fin (size n))
    (p : Placed b i.val (size n) a) (h : addRow b a i.val = some y) :
    Placed b (i.val+1) (size n) y := by
  unfold addRow at h
  obtain ⟨w,pw,ret⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj ret]
  have r := p.rows
  have s := p.heap
  refine ⟨by simp [r],by simp [s,Nat.add_assoc],?_⟩
  intro j hj
  by_cases eq : j = i.val
  · subst j
    refine ⟨w,pw,?_⟩
    dsimp only
    rw [ite_eq_right (by omega),push_read _ _ _ (by omega),push_read _ _ _ (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨rfl,rfl⟩
  obtain ⟨z,hz,hh⟩ := p.get j (by omega)
  refine ⟨z,hz,?_⟩
  dsimp only at hh ⊢
  rw [ite_eq_right (by omega)] at hh ⊢
  rw [push_read _ _ _ (by omega),push_read _ _ _ (by omega),
    ite_eq_left (by omega),ite_eq_left (by omega)]
  exact hh

theorem collected {n : Nat} {b : Batch n} {a : Tables} (h : collect b = some a) :
    Placed b (size n) (size n) a :=
  afterLoop (fun k => Placed b k (size n)) (start_rows b) (fun i _ _ => add_one i) h

def Packable {n : Nat} (b : Batch n) := ∀ i < size n, ∃ w, pack (row b i) = some w

theorem collect_iff {n : Nat} (b : Batch n) : (∃ a, collect b = some a) ↔ Packable b := by
  constructor
  · rintro ⟨a,h⟩ i hi
    obtain ⟨w,hw,_⟩ := (collected h).get i hi
    exact ⟨w,hw⟩
  · intro ok
    suffices ∃ a, collect b = some a ∧ True from this.imp (fun _ h => h.1)
    apply loopM (n:=size n) (f:=addRow b) 0 (empty n) (fun _ _ => True) trivial
    intro i v _
    obtain ⟨w,hw⟩ := ok i.val i.isLt
    simp only [Nat.zero_add,addRow,hw,Option.bind_eq_bind,Option.bind_some]
    exact ⟨_,rfl,trivial⟩

end MldsaGkr.Prover.Sponge
