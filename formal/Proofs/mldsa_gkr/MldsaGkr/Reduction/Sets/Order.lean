import MldsaGkr.Profiles.Data
import MldsaGkr.Reduction.Sets.Trees
import MldsaGkr.Reduction.Sets.Gadgets
import MldsaGkr.Reduction.Sets.Words

namespace MldsaGkr.Reduction.Sets
open MLDSA.Spec Bridge.Sets Rows.Parametric
open ProductDescent (Tree tables rowTable)
open Bridge.ConstraintWiring (Table)
open LinearConsistency (pinSlot pinFamilies familyLoop)
open TerminalDraw (Bits weight)

def tableId : Table → Nat
  | .rd => 0 | .zd => 1 | .xa => 2 | .sc => 3 | .sj => 4
  | .sb => 5 | .hd => 6 | .he => 7 | .ah => 8

def factorId : Tree → Nat
  | .xa => 0 | .sc => 1 | .hd => 2 | .ah => 3 | .sj => 4 | .rd => 5

variable (p : Params)

def constraints := ((regions p).map (·.2.2.2)).sum
def retained := ((regions p).map (·.2.2.1)).sum

theorem factor_order (hp : Wide p) (t : Tree) :
    tables.map (fun a => tableId (rowTable a)) = [2,3,6,8,4,0] ∧
    tables[factorId t]? = some t ∧
    ((regions p).map (·.2.1))[tableId (rowTable t)]? = some (rowLog p t) ∧
    rowLog p t ≤ matrixLog p ∧
    tables.map (fun a => constraints p + factorId a) =
      List.range' (if p.k = 6 then 465 else 513) 6 := by
  rcases hp with rfl|rfl <;> cases t <;> decide +kernel

-- The last eleven openings read the sample indices at the high six sparse coordinates.
def openingGroups := ((regions p).zipIdx.map fun (r,id) =>
    (id,if id = 5 then 11 else if id = 6 then 8*p.k else 0,r.2.2.1,0,r.2.1)) ++
    [(5,0,11,8,14)]

theorem row_order (hp : Wide p) :
    (openingGroups p).map (·.1) = [0,1,2,3,4,5,6,7,8,5] ∧
    (openingGroups p).map (·.2.2.2) =
      [(0,11),(0,11),(0,matrixLog p),(0,9),(0,6),(0,14),(0,7),(0,0),(0,matrixLog p-1),(8,14)] ∧
    (openingGroups p).map (·.2.1) = [0,0,0,0,0,11,8*p.k,0,0,0] ∧
    ((openingGroups p).map (·.2.2.1)).sum = retained p+11 ∧
    (regions p).map (·.2.2.2) =
      (if p.k = 6 then [131,105,33,27,0,13,106,50,0] else [131,104,33,25,0,13,138,69,0]) := by
  rcases hp with rfl|rfl <;> decide +kernel

-- Compare the physical axes with the stored transcript profile.
theorem profile_order (hp : Wide p) :
    let a := (Profiles.data (if p.k = 6 then .dsa65 else .dsa87)).layout
    a.base + 6 = 23 ∧ a.productLogs = tables.map (rowLog p) ∧
    a.rowLog = matrixLog p ∧ a.equations = constraints p ∧
    a.openings = ((openingGroups p).map (·.2.2.1)).sum ∧ 2^a.keccakLog = slots p ∧
    a.familyLogs.map (fun l => 2^l) =
      (List.finRange 3).map (fun f => 1024 * members f) ++ [2048] ∧
    a.drawDim = (dimensions p).foldl max 0 ∧ a.linearItems = 45+a.openings+(8+8+8+1) := by
  rcases hp with rfl|rfl <;> decide +kernel

theorem linear_order (hp : Wide p) :
    pinFamilies.map (fun f => (pinSlot f).val) = familyLoop ∧
    (dimensions p).foldl max 0 = 20 ∧
    (List.finRange 3).map (fun f => 2^10 * members f) ++ [2048] =
      [2^14,2^13,2^10,2^11] ∧
    [0,trCount p,trCount p+1,ballStart p,leafStart p,nodeStart p] =
      (if p.k = 6 then [0,15,16,23,25,41] else [0,20,21,30,32,52]) ∧
    slots p = 2^(if p.k = 6 then 8 else 9) ∧ streams p + 6 ≤ 64 ∧
    retained p + 11 = (if p.k = 6 then 645 else 707) ∧
    45 + (retained p + 11) + (8+8+8+1) = (if p.k = 6 then 715 else 777) := by
  rcases hp with rfl|rfl <;> decide +kernel

-- Invert the two slot maps, including unused slots in the last allocated blocks.
theorem slot_order (t : Nat) :
    liveSlot p t ↔
      (∃ s < streams p, ∃ b < 6, t = 8*s+b) ∨
      (∃ j ≤ nodeStart p, t = Bridge.SignatureHash.slot j) := by
  unfold liveSlot Bridge.SignatureHash.slot
  constructor
  · split
    · exact fun h => .inl ⟨_,h,t%8,by omega,by omega⟩
    · exact fun h => .inr ⟨_,h,by omega⟩
  · rintro (⟨s,hs,b,hb,rfl⟩|⟨j,hj,rfl⟩) <;> split <;> omega

theorem theta_order (hp : Wide p) :
    let o := retained p + 11
    let a := 45 + o
    List.range' 0 17 ++ List.range' 17 2 ++ List.range' 19 25 ++ List.range' 44 1 ++
      List.range' 45 o ++ List.range' a 8 ++ List.range' (a+8) 8 ++ List.range' (a+16) 8 ++
      List.range' (a+24) 1 = List.range (if p.k = 6 then 715 else 777) := by
  dsimp only
  rw [← (linear_order p hp).2.2.2.2.2.2.2,List.range_eq_range']
  have add (i j : Nat) : List.range' 0 i ++ List.range' i j = List.range' 0 (i+j) := by
    simpa only [Nat.zero_add] using List.range'_append_1 (s := 0) (m := i) (n := j)
  rw [add 17 2,add 19 25,add 44 1,add 45 _,add _ 8,add _ 8,add _ 8,add _ 1]

theorem lane_order (hp : Wide p) (h t : Nat) (hh : h < streams p+6) (ht : t < slots p)
    (l : Fin 25) :
    32*h+l.val < 2048 ∧ 2048 ≤ 2048+32*t+l.val ∧ 2048+32*t+l.val < 2^20 ∧
    (LinearConsistency.ThetaTerm.outLane l).exponent.val = 19+l.val ∧
    LinearConsistency.ThetaTerm.middle.exponent.val = 44 ∧ 19+l.val < 44 := by
  obtain ⟨_,_,_,_,sz,lim,_⟩ := linear_order p hp
  have bound : slots p ≤ 512 := by rw [sz]; split <;> decide
  exact ⟨by omega,by omega,by omega,rfl,rfl,by omega⟩

theorem packed_selector {d : Nat} (pos : Fin (2^d)) (i : Nat) (h : Fin 8) (j : Fin 128) :
    let k := pos.val + 2^d * (1024*i+128*h.val+j.val)
    k%2^d = pos.val ∧ k/2^d/1024 = i ∧
    (SelectionHandoff.binIndex ⟨k/2^d%1024,by omega⟩).val =
      Bridge.Gadget.orderIndex (Lattice.Parametric.slot h j) := by
  simp only [SelectionHandoff.binIndex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pos.isLt,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt pos.isLt,zero_add]
  exact ⟨trivial,(selector_order i h j).1,(selector_order i h j).2.2.2.1⟩

noncomputable section

variable {E : Type} [Field E] (embed : BitVec 64 ↪ E) {d : Nat}
  (g : Stack (2^d)) (β α : E)

theorem batch_sum (hp : Wide p) (c : ∀ i, Cubes p (position g i))
    (w : ∀ i, LinearBits p (position g i))
    (x : ∀ t, Fin (rowLog p t) → E) (y : Tree → Fin d → E) :
    (tables.map fun t => α^(constraints p + factorId t) *
      ∑ i : Bits d, ∑ s : Bits (matrixLog p-rowLog p t), ∑ r : Bits (rowLog p t),
        ((∏ j, if s j then (1:E) else 0) * weight (y t) i * weight (x t) r) *
          leafAt embed p g β t (TerminalDraw.address _ i) (TerminalDraw.address _ r).val).sum =
    (tables.map fun t => α^(constraints p + factorId t) *
      ProductTreeStep.mle (List.ofFn (x t) ++ List.ofFn (y t)) (committed embed p g β t)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [cube_leaf_sum, committed_eq _ _ _ _ hp t c w, layer, ProductTreeStep.Physical.node_zero]

end
end MldsaGkr.Reduction.Sets
