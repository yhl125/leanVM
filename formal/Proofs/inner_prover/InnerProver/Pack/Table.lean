import InnerProver.Pack.Stripe

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

theorem steps64 (n : Nat) : List.range' 0 n 64 = (List.range' 0 n).map (64*·) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range'_concat,List.range'_1_concat,ih,List.map_append];simp

def count (t : Table) := t.primary+t.gates-views t
def stop (t : Table) := t.base+t.height*count t
def chunks (t : Table) := ([:t.height:64] : Std.Legacy.Range).size

theorem table_bounds (t : Table) :
    views t ≤ t.primary ∧ stop t ≤ 64*43026 ∧ 524288 ≤ t.base ∧
    width t*chunks t = t.height ∧ (width t = 64 ∨ width t = 1 ∧ chunks t = 1) := by
  cases t <;> decide

theorem col_addr (t : Table) (first c : Nat) :
    columnOffset t first (views t+c) = t.base+t.height*c+first := by
  cases t <;> simp (disch:=omega) [columnOffset,views]

private def scatter (t : Table) (first : Nat) (a : Words) (w : Words) (c : Nat) :=
  addBits w (columnOffset t first c) (a[c]! &&& mask t)

private def tile (x : Signed) (p : Position) (t : Table) (st : Words × Nat)
    (idx : Nat) : Option (Words × Nat) := do
  let first := 64*idx
  let pair := blockVals x p t first st.2
  let c := planes pair.2 0 t.primary
  let full ← complete (mask t) c (template t (fun b => c[b]!) (publicCols t first))
  guard (full.size == t.primary+t.gates)
  return ((List.range' (views t) (full.size-views t)).foldl (scatter t first full) st.1,pair.1)

theorem range_size (a b : Nat) : ([a:b] : Std.Legacy.Range).size = b-a := by simp

private theorem tile_fold (w : Words) (x : Signed) (p : Position) (t : Table) :
    tableWords w x p t = Prod.fst <$>
      (List.range' 0 (chunks t)).foldlM (tile x p t) (w,0) := by
  simp only [tableWords,Std.Legacy.Range.forIn_eq_forIn_range',range_size,List.forIn_pure_yield_eq_foldl,
    pure_bind,Nat.add_sub_cancel_left,steps64,List.forIn_map,bind_pure_comp]
  rw [option_forIn _ _ _ (tile x p t)]
  · rfl
  intro i st
  simp only [tile,map_bind,map_pure]
  cases t <;> kernel_rfl

def source (x : Signed) (p : Position) (d : Decoded) (t : Table) (c r : Nat) :=
  entry x p d t r (views t+c)

private theorem place_cols (x : Signed) (p : Position) (d : Decoded) (t : Table) (first : Nat)
    (hr : first+width t ≤ t.height) (ha : first%64 = 0) (w : Words) (hw : w.size = 43026)
    (a : Words) (len : a.size = t.primary+t.gates)
    (read : ∀ c < a.size, ∀ j < width t, lsb j a[c]! = entry x p d t (first+j) c) :
    Stripe w ((List.range' (views t) (a.size-views t)).foldl (scatter t first a) w)
      t.base t.height (count t) first (first+width t) true (source x p d t) := by
  have fit : t.base+t.height*count t ≤ 64*w.size := by rw [hw]; exact (table_bounds t).2.1
  rw [len]
  apply stripe_cols _ _ _ _ _ fit hr
  intro c hc v hv
  let off := t.base+t.height*c+first
  have range : off%64+width t ≤ 64 := by
    cases t <;> simp only [off,Table.base,Table.height,width] <;> omega
  have live : off < 64*v.size := by
    have pos : 0 < width t := by cases t <;> decide
    rw [hv]
    exact Nat.lt_of_lt_of_le (in_stripe hc (by omega)) fit
  rw [scatter,col_addr]
  let z := a[views t+c]! &&& mask t
  have step := set_part v off (width t) z range live (by
    intro j hj h
    rw [show z = _ from rfl,lsb_and,mask_bit _ j hj,decide_eq_false (by omega),Bool.and_false])
  refine ⟨step.toChange,?_⟩
  intro j hj
  have e : lsb j z = source x p d t c (first+j) := by
    have lt : views t+c < a.size := by unfold count at hc; omega
    rw [show z = _ from rfl,lsb_and,mask_bit t _ (lt_of_lt_of_le hj (width_le t)),
      decide_eq_true hj,Bool.and_true,read _ lt j hj]; rfl
  rw [← e]
  exact step.read j hj

theorem table_done {x ws p d} (h : RecordValues x ws p d) (ok : GoodRows x p d)
    (w : Words) (hw : w.size = 43026) (t : Table) :
    ∃ v, tableWords w x p t = some v ∧
      Stripe w v t.base t.height (count t) 0 t.height true (source x p d t) := by
  let P (k : Nat) (st : Words × Nat) := incoming p d t (width t*k) st.2 ∧
    Stripe w st.1 t.base t.height (count t) 0 (width t*k) true (source x p d t)
  obtain ⟨_,_,_,sz,block⟩ := table_bounds t
  rw [tile_fold]
  suffices ∃ st, (List.range' 0 (chunks t)).foldlM (tile x p t) (w,0) = some st ∧ P (chunks t) st by
    obtain ⟨st,e,_,b⟩ := this
    rw [sz] at b
    exact ⟨st.1,by rw [e]; rfl,b⟩
  apply loopM (n:=chunks t) 0 _ P
  · dsimp only [P]
    simp only [Nat.mul_zero]
    exact ⟨seed_ord p d t,stripe_init _⟩
  intro i st prev
  have idx : 64*i.val = width t*i.val := by
    rcases block with e|⟨e,n⟩
    · rw [e]
    · rw [show i.val = 0 by omega]; simp
  let a := width t*i.val
  have hr : a+width t ≤ t.height := by
    rw [← sz,show a+width t = width t*(i.val+1) from (Nat.mul_succ ..).symm]
    exact Nat.mul_le_mul_left _ i.isLt
  obtain ⟨next,len,read⟩ := block_vals h t a st.2 hr prev.1
  obtain ⟨v,done,szv,hv⟩ := full_cols ok t a hr _ len read
  have e := place_cols x p d t a hr (by rw [← show 64*i.val = a from idx]; omega)
    st.1 (prev.2.size.trans hw) v szv hv
  refine ⟨((List.range' (views t) (v.size-views t)).foldl (scatter t a v) st.1, (blockVals x p t a st.2).1),?_,?_⟩
  · rw [Nat.zero_add,tile,show 64*i.val = a from idx]
    simp [done,szv,guard]
  · dsimp only [P]
    rw [Nat.mul_succ]
    exact ⟨next,prev.2.join e (by omega)⟩

end MldsaGkr.Prover.Pack
