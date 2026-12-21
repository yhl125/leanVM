import MldsaGkr.Reduction.Sets.Domains
import MldsaGkr.Reduction.Sets.Sums

namespace MldsaGkr.Reduction.Sets
open Bridge.Sets MLDSA.Spec Rows.Parametric
open ProductDescent (Tree)
open ProductTreeStep
open ProductTreeStep.Physical (factor node node_succ node_zero)
open Finset Polynomial
open TerminalDraw (Bits weight)

noncomputable section

variable {E : Type} [Field E] (embed : BitVec 64 ↪ E) (p : Params) {d : Nat}
  (g : Stack (2^d)) (β : E)

def leafAt (t : Tree) (i : Fin (2^d)) (r : Nat) :=
  factor embed β ((emit p g t i r).map encode)

theorem identity_leaf (hp : Wide p) (t : Tree) (i : Fin (2^d)) (r : Nat)
    (off : inside (mask p t) r = false ∨ emit p g t i r = none) :
    leafAt embed p g β t i r = 1 := by
  have h := off.elim (outside_mask p g hp t i r) id
  rw [leafAt,h]
  rfl

def baseTable (t : Tree) (k : Nat) :=
  let m := 2^rowLog p t
  if h : k/m < 2^d then leafAt embed p g β t ⟨_,h⟩ (k%m) else 1

def committed (t : Tree) (k : Nat) :=
  let m := 2^rowLog p t
  if h : k/m < 2^d then factor embed β ((rowToken p g t ⟨_,h⟩ (k%m)).map encode) else 1

theorem committed_eq (hp : Wide p) (t : Tree) (c : ∀ i, Cubes p (position g i))
    (w : ∀ i, LinearBits p (position g i)) :
    committed embed p g β t = baseTable embed p g β t := by
  funext k
  simp only [committed,baseTable,leafAt]
  split
  · rw [port_eq p g hp t _ _ (c _) (w _)]
  · rfl

theorem leaf_address (t : Tree) (i : Fin (2^d)) (r : Nat) (hr : r < 2^rowLog p t) :
    baseTable embed p g β t (r + 2^rowLog p t*i.val) = leafAt embed p g β t i r := by
  simp only [baseTable,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hr,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,dite_eq_left i.isLt]

def layer (t : Tree) (h : Nat) := node h (baseTable embed p g β t)

theorem layer_sum (t : Tree) (h : Nat) (rs : List E) :
    mle rs (layer embed p g β t (h+1)) =
      partialSum rs (lo (layer embed p g β t h)) (hi (layer embed p g β t h)) := by
  rw [layer,node_succ]
  rfl

theorem leaf_sum (t : Tree) (x : Fin (rowLog p t) → E) (y : Fin d → E) :
    mle (List.ofFn x ++ List.ofFn y) (layer embed p g β t 0) =
      ∑ i : Bits d, weight y i * ∑ r : Bits (rowLog p t),
        weight x r * leafAt embed p g β t (TerminalDraw.address _ i) (TerminalDraw.address _ r).val := by
  rw [layer,node_zero,split_sum]
  simp only [leaf_address _ _ _ _ _ _ _ (Fin.isLt _)]

theorem cube_leaf_sum (t : Tree) (x : Fin (rowLog p t) → E) (y : Fin d → E) :
    (∑ i : Bits d, ∑ s : Bits (matrixLog p-rowLog p t), ∑ r : Bits (rowLog p t),
      ((∏ j, if s j then (1:E) else 0) * weight y i * weight x r) *
        leafAt embed p g β t (TerminalDraw.address _ i) (TerminalDraw.address _ r).val) =
    mle (List.ofFn x ++ List.ofFn y) (layer embed p g β t 0) := by
  rw [layer,node_zero,← padded_sum (skip := matrixLog p-rowLog p t)]
  simp only [leaf_address _ _ _ _ _ _ _ (Fin.isLt _)]

-- At each descent step, exclude a false pair surviving the blend and a false
-- sum surviving the binding rounds. The final opening is on the row kernel.
def Descent (a : Table E) (height : Nat) (root : E) : Prop :=
  ∃ (pt : Nat → List E) (claim : Nat → E), pt 0 = [] ∧ claim 0 = root ∧
    claim height = mle (pt height) a ∧
    ∀ j < height, ∃ (bind : Fin j → E) (pair x y : E),
      let b := node (height-(j+1)) a
      let l := mle (List.ofFn bind) (lo b)
      let r := mle (List.ofFn bind) (hi b)
      pt (j+1) = pair :: List.ofFn bind ∧ claim (j+1) = blend pair x y ∧
      (blend pair x y = blend pair l r → x = l ∧ y = r) ∧
      (x = l → y = r → claim j = partialSum (pt j) (lo b) (hi b))

theorem descend {a : Table E} {height : Nat} {root : E}
    (h : Descent a height root) : root = node height a 0 := by
  obtain ⟨pt,claim,empty,start,leaf,step⟩ := h
  have ok (j : Nat) (hj : j ≤ height) : claim j = mle (pt j) (node (height-j) a) := by
    induction hj using Nat.decreasingInduction with
    | self => simpa using leaf
    | of_succ j smaller ih =>
      obtain ⟨bind,pair,x,y,point,value,pairOK,bindOK⟩ := step j smaller
      rw [point,value,prepend_pair] at ih
      rw [show height-j = height-(j+1)+1 by omega,node_succ,descent_sum]
      exact bindOK (pairOK ih).1 (pairOK ih).2
  simpa only [start,empty,Nat.sub_zero,mle_nil] using ok 0 (Nat.zero_le _)

def poly (t : Tree) := ProductShift.product embed ((tokens p g t).map encode)

private theorem eval_selected {α : Type} (f : α → Option (Token p (2^d))) (s : Multiset α) :
    (ProductShift.product embed ((s.filterMap f).map encode)).eval β =
      (s.map fun x => factor embed β ((f x).map encode)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [ProductShift.product]
  | cons a s ih =>
    cases h : f a <;> simp_all [ProductShift.product,factor]

private def place (hp : Wide p) (t : Tree) (x : Fin (2^d) × Input p t) :
    Fin (2^(d+rowLog p t)) :=
  ⟨offset p t x.2 + 2^rowLog p t*x.1.val,by
    rw [pow_add,Nat.mul_comm (2^d)]
    have h := Nat.mul_le_mul_left (2^rowLog p t) x.1.isLt
    rw [Nat.mul_succ] at h
    have := offset_lt p hp t x.2
    omega⟩

private def unplace (t : Tree) (k : Nat) : Option (Fin (2^d) × Input p t) :=
  let m := 2^rowLog p t
  if h : k/m < 2^d then (parse p t (k%m)).map fun x => (⟨_,h⟩,x) else none

private theorem unplace_place (hp : Wide p) (t : Tree) (x : Fin (2^d) × Input p t) :
    unplace p t (place p hp t x).val = some x := by
  have h := offset_lt p hp t x.2
  simp only [unplace,place,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,dite_eq_left x.1.isLt,parse_offset]
  rfl

theorem root_eq (hp : Wide p) (t : Tree) :
    layer embed p g β t (d+rowLog p t) 0 = (poly embed p g t).eval β := by
  let _ := finite p t
  let a := baseTable embed p g β t
  let f := fun x => factor embed β ((tokenAt p g t x).map encode)
  have inj : Function.Injective (place (d := d) p hp t) := by
    intro x y h
    have e := congrArg (fun k => unplace (d := d) p t k.val) h
    simpa only [unplace_place,Option.some.injEq] using e
  have full : (∏ x, f x) = ∏ k : Fin (2^(d+rowLog p t)), a k.val := by
    apply Fintype.prod_of_injective (place p hp t) inj
    · intro k hk
      unfold a baseTable
      dsimp only
      split
      · rename_i hi
        unfold leafAt emit
        cases he : parse p t (k.val%2^rowLog p t) with
        | none => rfl
        | some x =>
          apply False.elim
          refine hk ⟨(⟨_,hi⟩,x),Fin.ext ?_⟩
          simp only [place,offset_parse p he]
          rw [Nat.add_comm,Nat.div_add_mod]
      · rfl
    · intro x
      dsimp only [a,place]
      rw [leaf_address _ _ _ _ _ _ _ (offset_lt p hp t x.2),leafAt,emit,parse_offset]
      rfl
  rw [Fin.prod_univ_eq_prod_range] at full
  have h : (List.range (2^(d+rowLog p t))).toFinset = range (2^(d+rowLog p t)) := by ext; simp
  rw [← h,List.prod_toFinset a List.nodup_range,prod_eq_multiset_prod] at full
  simp only [layer,node,Nat.mul_zero,Nat.zero_add,poly,tokens,selected,eval_selected]
  exact full.symm

def left := tokens p g .xa + tokens p g .sc + tokens p g .hd
def right := tokens p g .ah + tokens p g .sj + tokens p g .rd

private theorem isolate (t : Tree) (k : Fin 4) :
    (tokens p g t).filter (fun a => a.kind = k) = if kind t = k then tokens p g t else 0 := by
  split
  · exact Multiset.filter_eq_self.mpr fun _ h => (token_kind p g t h).trans ‹_›
  · exact Multiset.filter_eq_nil.mpr fun _ h he => ‹kind t ≠ k› ((token_kind p g t h).symm.trans he)

theorem separate (h : left p g = right p g) : Products p g := by
  have eq (k : Fin 4) := congrArg (Multiset.filter (fun a : Token p (2^d) => a.kind = k)) h
  constructor
  · apply congrArg (Multiset.map encode)
    change tokens p g .xa = tokens p g .ah
    simpa [left,right,isolate,kind] using eq 1
  · apply congrArg (Multiset.map encode)
    change tokens p g .sc = tokens p g .sj
    simpa [left,right,isolate,kind] using eq 2
  · apply congrArg (Multiset.map encode)
    change tokens p g .hd = tokens p g .rd
    simpa [left,right,isolate,kind] using eq 3

variable [CharP E 2]

-- Exclude equality at this shift only when the two polynomials differ.
def ShiftOK :=
  let l := ProductShift.product embed ((left p g).map encode)
  let r := ProductShift.product embed ((right p g).map encode)
  l ≠ r → l.eval β ≠ r.eval β

theorem products (hp : Wide p) (cap : d ≤ 23) (shift : ShiftOK embed p g β)
    (c : ∀ i, Cubes p (position g i)) (w : ∀ i, LinearBits p (position g i))
    (roots : Tree → E) (steps : ∀ t, Descent (committed embed p g β t) (d+rowLog p t) (roots t))
    (pass : roots .xa * roots .sc * roots .hd = roots .ah * roots .sj * roots .rd) :
    Products p g := by
  have truth (t : Tree) : roots t = layer embed p g β t (d+rowLog p t) 0 := by
    rw [descend (steps t),committed_eq _ _ _ _ hp _ c w]
    rfl
  have eq : ProductShift.product embed ((left p g).map encode) =
      ProductShift.product embed ((right p g).map encode) := by
    by_contra ne
    apply shift ne
    simp only [truth,root_eq _ _ _ _ hp,poly] at pass
    simpa only [left,right,Multiset.map_add,ProductShift.product,Multiset.prod_add,Polynomial.eval_mul] using pass
  have keys : (left p g).map encode = (right p g).map encode := by
    apply Multiset.map_injective embed.injective
    simpa only [ProductShift.product,← CharTwo.sub_eq_add,roots_multiset_prod_X_sub_C]
      using congrArg Polynomial.roots eq
  exact separate p g (exact_keys hp (Nat.pow_le_pow_right (by decide) (by omega)) keys)

end
end MldsaGkr.Reduction.Sets
