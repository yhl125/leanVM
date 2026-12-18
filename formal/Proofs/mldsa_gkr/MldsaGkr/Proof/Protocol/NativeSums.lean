import MldsaGkr.Proof.Protocol.LinearPins
namespace MldsaGkr.Proof.Protocol

variable {A : Type*}
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency TerminalDraw
open MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

theorem list_steps (xs : List A) (step : A → E → Id (ForInStep E)) (f : A → E) (init : E)
    (h : ∀ a ∈ xs, ∀ s, step a s = .yield (s+f a)) :
    forIn xs init step = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp; rfl
  | cons v vs ih =>
    rw [List.forIn_cons]
    rw [h v List.mem_cons_self]
    change forIn vs (init+f v) step = _
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)),List.map_cons,List.sum_cons,add_assoc]

theorem range_values (n : Nat) (f : Nat → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

theorem range_steps (n : Nat) (step : Nat → E → Id (ForInStep E)) (f : Nat → E) (init : E)
    (h : ∀ i<n, ∀ s, step i s = .yield (s+f i)) :
    forIn [:n] init step = init + ∑ i ∈ range n, f i := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have size : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  change forIn (List.range' 0 ([:n] : Std.Legacy.Range).size) init step = _
  rw [size,←List.range_eq_range',list_steps _ step f init (fun i hi => h i (List.mem_range.mp hi))]
  rw [range_values]

def flatSchedules : List (MldsaGkr.Bridge.ConstraintWiring.Family × Nat × Nat) :=
  [(.responseBits,0,5),(.highBits,7,3),(.matrixCandidate,8,5),(.matrixCounter,9,4),(.challengeByte,10,3),(.challengeCounter,11,3),
   (.signBit,12,0),(.challengeRecurrence,13,1),(.hintIndex,14,3),(.hintEndpoint,15,3),(.messagePrefix,16,0)]

private theorem schedule_match {f k b} (h : (f,k,b) ∈ flatSchedules) :
    (Data.wiringDimensions.getD k 0 = localDim f) ∧ 2^b = stride f ∧ k = (pinSlot f).val := by
  have data : flatSchedules.all (fun (f,k,b) => decide (Data.wiringDimensions.getD k 0 = localDim f ∧
    2^b = stride f ∧ k=(pinSlot f).val)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp data (f,k,b) h)

def familyAt (tau : List E) (bit : Nat → E) (one : E) (f : MldsaGkr.Bridge.ConstraintWiring.Family) :=
  ∑ j : Fin (2^localDim f), eqAt (tau.take (localDim f)) j * pinPair bit one f j

scoped macro "rawConstraint" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.flatTerm))
local macro "unfoldConstraint" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.flatTerm)
  `(tactic| unfold $id:ident)

set_option maxRecDepth 8192 in
theorem constraintRows_sum (rhs : Bool) (bit : Nat → E) (theta : Array E) (tau : List E) (ht : tau.length = locationDim) :
    rawConstraint rhs bit theta tau = (flatSchedules.map fun (f,id,_) =>
      theta.getD id 0 * familyAt tau bit (if rhs then 1 else 0) f).sum := by
  let one : E := if rhs then 1 else 0
  unfoldConstraint
  change forIn (m := Id) flatSchedules (0:E) _ = _
  rw [←zero_add ((flatSchedules.map _).sum)]
  apply list_steps
  rintro ⟨f,k,b⟩ mem s
  obtain ⟨hd,hb,_⟩ := schedule_match mem
  let pt := tau.take (localDim f)
  have len : pt.length = localDim f := by simp [pt,ht,local_le]
  let weight := fun (j : Nat) => eqAt pt j * pinPair bit one f j
  dsimp only
  rw [hd,hb]
  change (do let v ← forIn [:(eqKernel pt).toArray.size] (0:E) _
             pure (ForInStep.yield (s+theta.getD k 0*v)) : Id (ForInStep E)) = _
  have size : (eqKernel pt).toArray.size = 2^localDim f := by simp [eqKernel_length,len]
  rw [range_steps _ _ weight 0]
  · simp only [size,zero_add,Finset.sum_range]
    rfl
  · intro j hj a
    have hj' : j < 2^pt.length := by simpa only [List.size_toArray,eqKernel_length] using hj
    have ker : (eqKernel pt).toArray.getD j 0 = eqAt pt j :=
      (kernelTap_eq pt j).trans (ite_eq_left hj')
    by_cases on : f.active (j/stride f) (j%stride f)
    · simp only [weight,pinPair,on,ite_true]
      generalize e : f.pins (j/stride f) (j%stride f) = pair
      rcases pair with ⟨a',b'⟩
      rw [←ker]
      cases a' <;> cases b' <;> rfl
    · simp only [weight,pinPair,on,ite_false,mul_zero,add_zero]
      rfl

end
end MldsaGkr.Proof.Protocol

