import InnerProver.Pack.Layout
import InnerProver.Pack.Padded

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open StatementTree

variable {n : Nat}

def item (b : Batch n) (i : Nat) : Signed := if h : i < n then b ⟨i,h⟩ else padding

def Sound (x : Signed) (a : Words) := ∃ w p d, RecordValues x w p d ∧ Stored x p d a

theorem pack_record {x : Signed} (hv : valid x) (hc : capped x) :
    ∃ a, pack x = some a ∧ Sound x a := by
  obtain ⟨w,p,d,e,v⟩ := position_complete x hv hc
  obtain ⟨clean,r⟩ := recorded v
  obtain ⟨a,f,h⟩ := packed v e (rows v) (clean.start x p d)
  exact ⟨a,f,w,p,d,v,stored h r⟩

theorem pack_item (b : Batch n) (hv : ∀ i, valid (b i)) (hc : ∀ i, capped (b i)) (i : Nat) :
    ∃ a, pack (item b i) = some a ∧ Sound (item b i) a := by
  unfold item
  split
  · exact pack_record (hv _) (hc _)
  · exact pack_record padding_valid padding_capped

abbrev Heap := Array Words × Array D32

def start (size : Nat) : Heap :=
  (Array.emptyWithCapacity size,Array.replicate size (Vector.replicate 32 0))

def putLeaf (b : Batch n) (st : Heap) (i : Nat) : Option Heap := do
  let x := item b i
  let ws ← pack x
  let a := sponge ws 20 20 11 (leaf (i < n) i (record x))
  return (st.1.push a.1,st.2.push (digestHead a.2))

def putNode (n : Nat) (st : Heap) (j : Nat) : Heap :=
  let i := 2^depth n-1-j
  let a := if i == 0 then header n (depth n) st.2[1]! else node st.2[2*i]! st.2[2*i+1]!
  let v := sponge st.1[i]! 21 31 1 a
  (st.1.set! i v.1,st.2.set! i (digestHead v.2))

def transpose (n : Nat) (a : Array Words) : WordStack n :=
  fun k => (a[k.val % 2^depth n]!.getD (k.val / 2^depth n) 0).toBitVec

theorem build_eq (b : Batch n) (lo : 1 ≤ n) (hi : n ≤ 2^24) :
    let size := 2^depth n
    buildStack n b = (do
      let s ← (List.range' 0 size).foldlM (putLeaf b) (start size)
      return transpose n ((List.range' 0 size).foldl (putNode n) s).1) := by
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  have go : (guard (1 ≤ n && n ≤ 2^24) : Option Unit) = some () := by simp [guard,lo]; exact hi
  simp only [buildStack,go,pure_bind,Option.bind_eq_bind,Option.bind_some,
    Std.Legacy.Range.forIn_eq_forIn_range',length,List.forIn_pure_yield_eq_foldl]
  rw [option_forIn _ _ _ (putLeaf b)]
  · rfl
  intro i v
  dsimp only [putLeaf,item]
  cases pack (if h : i < n then b ⟨i,h⟩ else padding) <;> rfl

def Built (b : Batch n) (k : Nat) (a : Heap) : Prop :=
  a.1.size = k ∧ ∀ i < k, Sound (item b i) a.1[i]!

theorem leaves (b : Batch n) (hv : ∀ i, valid (b i)) (hc : ∀ i, capped (b i)) (size : Nat) :
    ∃ a, (List.range' 0 size).foldlM (putLeaf b) (start size) = some a ∧ Built b size a := by
  apply loopM 0 (start size) (Built b)
  · exact ⟨rfl,by simp⟩
  intro i st h
  obtain ⟨a,packEq,w,p,d,v,s⟩ := pack_item b hv hc i
  let x := item b i
  let z := sponge a 20 20 11 (leaf (i.val < n) i (record x))
  refine ⟨(st.1.push z.1,st.2.push (digestHead z.2)),?_,?_,?_⟩
  · rw [Nat.zero_add,putLeaf,packEq]; rfl
  · simp [h.1]
  intro j hj
  dsimp only
  rw [push_read _ _ _ (by rw [h.1]; exact hj),h.1]
  split
  · next lt => exact h.2 j lt
  · rw [show j = i.val by omega]
    exact ⟨w,p,d,v,s.tree (by unfold Safe; decide) (by decide) (by decide) _⟩

theorem nodes (b : Batch n) (a : Heap) (h : Built b (2^depth n) a) :
    Built b (2^depth n) ((List.range' 0 (2^depth n)).foldl (putNode n) a) := by
  apply loop 0 a (fun _ => Built b (2^depth n)) h
  intro j st prev
  have sz := prev.1
  rw [Nat.zero_add]
  unfold putNode
  dsimp only
  rw [Array.set!_eq_setIfInBounds]
  refine ⟨by simp [sz],?_⟩
  intro i hi
  rw [set_read _ _ _ i (by omega)]
  split
  · next e =>
    rw [← e] at hi ⊢
    obtain ⟨w,p,d,v,s⟩ := prev.2 _ hi
    exact ⟨w,p,d,v,s.tree (by unfold Safe; decide) (by decide) (by decide) _⟩
  · exact prev.2 i hi

theorem lookup (a : Array Words) (i : Fin (2^depth n)) (sz : a[i.val]!.size = 43026)
    (k : Nat) (hk : k < 64*43026) : MatrixRows.plane (transpose n a) i k = atBit a[i.val]! k := by
  have pos : 0 < 2^depth n := pow_pos (by decide) _
  simp only [MatrixRows.plane,MatrixRows.localWord,dite_eq_left (show k/64 < 65536 by omega),
    transpose,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  have valid : k/64 < a[i.val]!.size := by omega
  rw [atBit,getElem!_pos a[i.val]! _ valid,Array.getD,dite_eq_left valid,lsb,BitVec.getLsbD]
  rfl

theorem build_layout (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24)
    (b : Batch n) (hv : ∀ i, valid (b i)) (hc : ∀ i, capped (b i)) :
    ∃ g, buildStack n b = some g ∧ ∀ i, ∃ p d, Layout g i (item b i.val) p d := by
  obtain ⟨a,e,h⟩ := leaves b hv hc (2^depth n)
  let f := (List.range' 0 (2^depth n)).foldl (putNode n) a
  refine ⟨transpose n f.1,?_,?_⟩
  · rw [build_eq b lo hi]
    rw [e]; rfl
  intro i
  obtain ⟨w,p,d,v,s⟩ := (nodes b a h).2 _ i.isLt
  exact ⟨p,d,layout_of v s (lookup f.1 i s.size)⟩

end MldsaGkr.Prover.Pack
