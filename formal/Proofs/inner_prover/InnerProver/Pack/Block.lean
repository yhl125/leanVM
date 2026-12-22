import InnerProver.Pack.Columns
import InnerProver.Pack.Planes

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

def width (t : Table) := min 64 t.height
def mask (t : Table) : UInt64 := if width t == 64 then ~~~0 else 1
def views : Table → Nat | .sb => 11 | .hd => 32 | _ => 0

def publicCols (t : Table) (first b : Nat) :=
  (List.range (width t)).foldl (fun a j =>
    if publicBit t (first+j) b then a ||| ((1 : UInt64) <<< j.toUInt64) else a) 0

def blockVals (x : Signed) (p : Position) (t : Table) (first v : Nat) :=
  (List.range' first (width t)).foldl (fun st r =>
    let e := row x p t r st.1
    (e.2,st.2.push e.1)) (v,(#[] : Poly))

theorem width_le (t : Table) : width t ≤ 64 := min_le_left ..

theorem mask_bit (t : Table) (j : Nat) (hj : j < 64) :
    lsb j (mask t) = decide (j < width t) := by
  by_cases h : width t = 64
  · simp only [mask,h,beq_self_eq_true,ite_true,decide_eq_true hj]
    change (~~~(0 : BitVec 64)).getLsbD j = true
    rw [BitVec.getLsbD_not,decide_eq_true hj]
    simp
  have one : width t = 1 := by cases t <;> first | rfl | exact False.elim (h rfl)
  simp [mask,one,lsb_one]

private theorem pub_eq (t : Table) (a j : Nat) (hj : j < width t) :
    lsb j ∘ publicCols t a = publicBit t (a+j) := by
  funext b
  have bound : j < 64 := Nat.lt_of_lt_of_le hj (width_le _)
  let P (k : Nat) (v : UInt64) := lsb j v =
    if j < k then publicBit t (a+j) b else false
  suffices P (width t) (publicCols t a b) from this.trans (ite_eq_left hj)
  rw [publicCols,List.range_eq_range']
  apply loop (n:=width t) 0 _ P
  · simp [P]
  intro i v hv
  have hi := Nat.lt_of_lt_of_le i.isLt (width_le _)
  simp only [P,Nat.zero_add] at *
  by_cases h : j = i.val
  · subst j
    split <;> simp_all [lsb_shift hi hi,lsb_one]
  · have e : lsb j ((1 : UInt64) <<< i.val.toUInt64) = false := by
      rw [lsb_shift bound hi,lsb_one]
      by_cases l : i.val ≤ j <;> simp [l]; omega
    split <;> simp [e,hv,show j < i.val+1 ↔ j < i.val by omega]

theorem block_vals {x ws p d} (h : RecordValues x ws p d) (t : Table) (first v : Nat)
    (hr : first+width t ≤ t.height) (hv : incoming p d t first v) :
    let pair := blockVals x p t first v
    incoming p d t (first+width t) pair.1 ∧ pair.2.size = width t ∧
    ∀ j < width t, pair.2[j]! = valueAt x p d t (first+j) := by
  let P (k : Nat) (st : Nat × Poly) := incoming p d t (first+k) st.1 ∧ st.2.size = k ∧
    ∀ j < k, st.2[j]! = valueAt x p d t (first+j)
  apply loop (n:=width t) first _ P
  · exact ⟨hv,rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  intro j st prev
  obtain ⟨e,f⟩ := row_step h t (first+j.val) (by omega) _ prev.1
  refine ⟨by rw [← Nat.add_assoc]; exact f, by simp [prev.2.1], ?_⟩
  intro i hi
  simp only [push_read _ _ _ (show i < st.2.size+1 by rw [prev.2.1];exact hi),prev.2.1]
  split
  · exact prev.2.2 i (by omega)
  · rw [show i = j.val by omega]; exact e

def GoodRows (x : Signed) (p : Position) (d : Decoded) : Prop :=
  ∀ t r, r < t.height → Zeroes (circuit x p d t r)

theorem full_cols {x p d} (ok : GoodRows x p d) (t : Table) (first : Nat)
    (hr : first+width t ≤ t.height) (xs : Poly) (hs : xs.size = width t)
    (read : ∀ j < width t, xs[j]! = valueAt x p d t (first+j)) :
    let cols := planes xs 0 t.primary
    ∃ a, complete (mask t) cols (template t (fun b : Nat => cols[b]!) (publicCols t first)) = some a ∧
      a.size = t.primary+t.gates ∧ ∀ c < a.size, ∀ j < width t,
        lsb j a[c]! = entry x p d t (first+j) c := by
  let cols := planes xs 0 t.primary
  let get := fun b : Nat => cols[b]!
  let q := template t get (publicCols t first)
  have bound : t.primary ≤ 64 := by cases t <;> decide
  obtain ⟨len,bits⟩ := planes_eq xs 0 t.primary bound
  change cols.size = t.primary at len
  have maps (j : Nat) (hj : j < width t) :
      (aux q).map (lsb j) = aux (circuit x p d t (first+j)) ∧
      q.eval.1.map (lsb j) = (circuit x p d t (first+j)).eval.1 := by
    have eq := transfer t get (publicCols t first) j (Nat.lt_of_lt_of_le hj (width_le _))
    rw [pub_eq t first _ hj,same_program t (d:=(valueAt x p d t (first+j)).testBit)
      (publicBit t (first+j)) (by
        intro c hc
        have e := bits c hc j (by rw [hs,Nat.sub_zero,min_eq_right (width_le t)]; exact hj)
        rw [Nat.zero_add,read j hj] at e
        exact e)] at eq
    exact eq
  have zero (z : UInt64) (hz : z ∈ q.eval.1) : z &&& mask t = 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change lsb j (z &&& mask t) = lsb j 0
    rw [lsb_and,mask_bit _ _ hj,lsb_zero]
    by_cases h : j < width t
    · have e := ok t (first+j) (by omega) (lsb j z) (by
        rw [← (maps _ h).2]; exact List.mem_map_of_mem hz)
      simp [e]
    · simp [h]
  have size : (cols ++ (aux q).toArray).size = t.primary+t.gates := by
    rw [Array.size_append,len,List.size_toArray,gate_count]
  refine ⟨_,finish_word q cols _ zero,size,?_⟩
  intro c hc j hj
  rw [size] at hc
  rw [Array.size_append] at size
  rw [SignatureHash.read_append _ _ _ (by rw [size]; exact hc),len,entry]
  by_cases h : c < t.primary
  · rw [ite_eq_left h,ite_eq_left h]
    have e := bits c h j (by rw [hs,Nat.sub_zero,min_eq_right (width_le t)]; exact hj)
    rw [Nat.zero_add,read j hj] at e
    exact e
  · have haux : c-t.primary < (aux q).length := by rw [gate_count]; omega
    rw [ite_eq_right h,ite_eq_right h,← (maps _ hj).1,getElem!_pos _ _ (by rw [List.size_toArray]; exact haux),
      List.getElem_toArray,getElem!_pos _ _ (by rw [List.length_map]; exact haux),List.getElem_map]

end MldsaGkr.Prover.Pack
