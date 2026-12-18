import MldsaGkr.Proof.Protocol.LinearEval
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency TerminalDraw
open MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
local macro "rowPort" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Matrix `MldsaGkr.Reduction.LinearConsistency.portRow))
local macro "rowConst" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Matrix `MldsaGkr.Reduction.LinearConsistency.constantRow))

private def indices (f : Verifier.Form) := f.2.map (Sum.inl : Nat → Nat ⊕ Nat)
private def exactDerived (k : Derived) (j : Nat) :=
  let t := k.table
  let f := portForm t k.key j
  (RowConstraints.portAt t k.key j).form = .affine f.1 (indices f).toFinset ∧ (indices f).Nodup

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem derived_forms (k : Derived) (j : Nat) (lt : j < k.width) : exactDerived k j := by
  have data : (List.range k.width).all (fun i =>
    let f := portForm k.table k.key i
    (RowConstraints.portAt k.table k.key i).form == .affine f.1 (indices f).toFinset &&
    decide (indices f).Nodup) = true := by cases k <;> decide +kernel
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,exactDerived] using
    List.all_eq_true.mp data j (List.mem_range.mpr lt)

def tapForm (bit : Nat → E) (one : E) (t : ConstraintTable) (row : Nat) (f : Verifier.Form) :=
  (if f.1 then one else 0) + sumE (f.2.map fun c => bit (columnOffset t row c))

def tapPin (bit : Nat → E) (one : E) : WireSource → E
  | .zero => 0
  | .bit a => bit a
  | .portBit t r k b => tapForm bit one t r (portForm t k b)

private theorem eval_derived {p} (M : SparseRow E p →ₗ[E] E) (i : Fin (2^p)) (bit : Nat → E)
    (pos one : E) (hc : ∀ a, M (cellRow i a) = pos * bit a)
    (h1 : M (Pi.single none 1) = pos * one) (k : Derived) (r j : Nat) (lt : j < k.width) :
    M (pinRow i (.portBit k.table r k.key j)) = pos * tapPin bit one (.portBit k.table r k.key j) := by
  let f := portForm k.table k.key j
  obtain ⟨hf,nd⟩ := derived_forms k j lt
  change M (rowPort i k.table r (RowConstraints.portAt k.table k.key j).form) = _
  rw [hf]
  change M (rowConst (FixedProjection.bitE f.1) + ∑ a ∈ (indices f).toFinset,
    match a with | .inl c => cellRow i (columnOffset k.table r c)
                 | .inr c => rowConst (FixedProjection.bitE (publicBit k.table r c))) = _
  rw [map_add,map_sum,List.sum_toFinset _ nd]
  simp only [indices,List.map_map,Function.comp_def,hc,tapPin,tapForm,LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,mul_add]
  have cc : M (rowConst (FixedProjection.bitE f.1) : SparseRow E p) = pos * (if f.1 then one else 0) := by
    cases h : f.1
    · change M (Pi.single none 0) = pos * 0
      simp
    · exact h1
  rw [cc]
  exact congrArg ((pos * (if f.1 then one else 0)) + ·) (List.sum_map_mul_left ..)
  
theorem eval_tap_pair {p} (M : SparseRow E p →ₗ[E] E) (i : Fin (2^p)) (bit : Nat → E)
    (pos one : E) (hc : ∀ a, M (cellRow i a) = pos * bit a)
    (h1 : M (Pi.single none 1) = pos * one) (f : MldsaGkr.Bridge.ConstraintWiring.Family) (r b : Nat)
    (active : f.active r b) :
    M (pinRow i (f.pins r b).1 + pinRow i (f.pins r b).2) =
      pos * (tapPin bit one (f.pins r b).1 + tapPin bit one (f.pins r b).2) := by
  rw [map_add,mul_add]
  have zero : M (pinRow i .zero) = pos * tapPin bit one .zero := by simp [pinRow,tapPin]
  cases f <;> simp only [MldsaGkr.Bridge.ConstraintWiring.Family.pins] <;> (try split_ifs) <;>
    apply congrArg₂ _ <;> first
      | exact hc _
      | exact zero
      | exact eval_derived M i bit pos one hc h1 .digit _ _ active.2
      | exact eval_derived M i bit pos one hc h1 .xaNext _ _ active.2
      | exact eval_derived M i bit pos one hc h1 .scNext _ _ active.2
      | exact eval_derived M i bit pos one hc h1 .sbNext _ _ active.2

def pinPair (bit : Nat → E) (one : E) (f : MldsaGkr.Bridge.ConstraintWiring.Family) (j : Nat) :=
  let r := j / stride f
  let b := j % stride f
  if f.active r b then tapPin bit one (f.pins r b).1 + tapPin bit one (f.pins r b).2 else 0

theorem eval_fold_pins {p} (f : MldsaGkr.Bridge.ConstraintWiring.Family) (M : SparseRow E p →ₗ[E] E)
    (tau pos : List E) (ht : tau.length = locationDim) (hp : pos.length = p)
    (bit : Nat → E) (w : Fin (2^p) → E) (one : E)
    (hc : ∀ i a, M (cellRow i a) = w i * bit a) (h1 : ∀ i, M (Pi.single none 1) = w i * one) :
    M (foldRows (local_le f) (fun i => (tau++pos).getD i.val 0) (familyRow f)) =
      (∑ i : Fin (2^p), eqAt pos i * w i) *
        ∑ j : Fin (2^localDim f), eqAt (tau.take (localDim f)) j * pinPair bit one f j := by
  rw [unfold_foldRows _ tau pos ht hp,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold familyRow taps pinPair
  simp only [nativePair_eq]
  by_cases on : f.active (j/stride f) (j%stride f)
  · simp only [(emitted_iff ..).mpr on,on,ite_true,eval_tap_pair M i bit (w i) one (hc i) (h1 i) _ _ _ on]
    ring
  · simp [on,mt (emitted_iff ..).mp on]

end
end MldsaGkr.Proof.Protocol

