import InnerProver.Linear.Emit
import MldsaGkr.Proof.Protocol.CompiledMatrix

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakGkr Finset
open MldsaGkr.Verifier (RowOpening)
open Bridge.ConstraintWiring Reduction LinearConsistency Proof.Protocol

variable {p : Nat} {A : Type} {observe : A → E} {push : Push p A} {M : SparseRow E p →ₗ[E] E}

/-- Reading one component after the update adds the indicated scalar. -/
def Adds (observe : A → E) (f : A → A) (v : E) : Prop := ∀ s, observe (f s) = observe s + v

theorem adds_id : Adds observe id 0 := by intro s; simp

theorem adds_list {B : Type} (xs : List B) (f : B → A → A) (v : B → E)
    (h : ∀ i, Adds observe (f i) (v i)) :
    Adds observe (fun s => xs.foldl (fun a i => f i a) s) (xs.map v).sum := by
  intro s
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih, h x, add_assoc]

theorem adds_each {n : Nat} {f : Fin n → A → A} {v : Fin n → E}
    (h : ∀ i, Adds observe (f i) (v i)) : Adds observe (each n f) (∑ i, v i) := by
  intro s
  rw [each,Fin.foldl_eq_foldl_finRange,← List.sum_ofFn,List.ofFn_eq_map]
  exact adds_list _ f v h s

structure Tracks (push : Push p A) (observe : A → E) (M : SparseRow E p →ₗ[E] E) : Prop where
  cell : ∀ i a w, Adds observe (push i a w) (w * M (cellRow i a))
  lit : ∀ v, M (Pi.single none v) = 0

theorem eq_read (r : List E) (i : Nat) (hi : i < 2^r.length) :
    (eqTable r).getD i 0 = eqAt r i := by
  rw [getD_toList, toList_eqTable, eqKernel_getD, ite_eq_left hi]

theorem bits_add (h : Tracks push observe M) (i : Fin (2^p)) (as : List Nat) (w : E) :
    Adds observe (bits push i as w) (w * (as.map fun a => M (cellRow i a)).sum) := by
  rw [← List.sum_map_mul_left]
  exact adds_list as (fun a => push i a w) _ (fun a => h.cell i a w)

private theorem pins_sum (bit : Nat → E) (a : WireSource) :
    ((pins a).map bit).sum = tapPin bit 0 a := by
  cases a <;> simp [pins,tapPin,tapForm,portBits,Function.comp_def,
    LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]

private theorem taps_sum (h : Tracks push observe M) (i : Fin (2^p))
    (f : Bridge.ConstraintWiring.Family) (r b : Nat) (active : f.active r b) :
    ((pins (f.pins r b).1 ++ pins (f.pins r b).2).map fun a => M (cellRow i a)).sum =
      M (pinRow i (f.pins r b).1 + pinRow i (f.pins r b).2) := by
  rw [List.map_append, List.sum_append, pins_sum, pins_sum,
    eval_tap_pair M i (fun a => M (cellRow i a)) 1 0 (by simp) (by simp [h.lit]) _ _ _ active,
    one_mul]

theorem flat_add (h : Tracks push observe M) (τ y : List E) (ht : τ.length = locationDim)
    (hy : y.length = p) (w : E) (f : Bridge.ConstraintWiring.Family) :
    Adds observe (flat push τ (eqTable y) w f)
      (w * M (foldRows (local_le f) (fun i => (τ++y).getD i.val 0) (familyRow f))) := by
  rw [unfold_foldRows _ τ y ht hy, sum_comm, mul_sum, flat]
  apply adds_each
  intro j
  dsimp only
  simp only [familyRow,taps,nativePair_eq,emitted_iff]
  split_ifs with active
  · rw [mul_sum]
    apply adds_each
    intro i
    have he : j.val < 2^(τ.take (localDim f)).length := by simp [ht,local_le]
    rw [eq_read _ _ he, eq_read y _ (hy ▸ i.isLt)]
    have right := bits_add h i (pins (f.pins (j.val/stride f) (j.val%stride f)).1 ++
      pins (f.pins (j.val/stride f) (j.val%stride f)).2)
      (w * (eqTable (τ.take (localDim f))).getD j 0 * (eqTable y).getD i 0)
    rw [taps_sum h _ _ _ _ active, eq_read _ _ he, eq_read y _ (hy ▸ i.isLt)] at right
    convert right using 1
    cases f.pins (j.val/stride f) (j.val%stride f)
    dsimp only
    ring
  · simp only [map_zero, mul_zero, sum_const_zero]
    exact adds_id

theorem opening_add (h : Tracks push observe M) (w : E) (o : RowOpening)
    (hp : o.position.length = p) :
    Adds observe (opening push w o) (w * M (openingRow o)) := by
  simp only [openingRow,map_add,h.lit,zero_add,map_sum,map_smul,smul_eq_mul, mul_sum,opening]
  apply adds_each
  intro i
  rw [← Fin.sum_univ_eq_sum_range]
  apply adds_each
  intro j
  rw [eq_read _ _ (hp ▸ i.isLt),eq_read _ _ j.isLt,← mul_assoc,← mul_assoc]
  exact h.cell _ _ _

end MldsaGkr.Prover.Linear
