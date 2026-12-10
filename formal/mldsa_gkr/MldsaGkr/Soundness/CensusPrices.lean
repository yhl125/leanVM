import MldsaGkr.Soundness.CensusGadget

namespace MldsaGkr.Census
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def classWeight (w : Weight) (rows : List Price) :=
  (rows.map fun r => r.repetitions*w r.work r.numerator).sum

theorem classWeight_append (w xs ys) : classWeight w (xs++ys) = classWeight w xs + classWeight w ys := by
  simp [classWeight]

private def flatWeight (w : Weight) (ms : List (String × Nat × Nat)) :=
  (ms.map fun m => m.2.2*w (grindingBits m.2.1) m.2.1).sum

private theorem adaptive_weight (w ms) : classWeight w (ms.map adaptive) = flatWeight w ms := by
  simp [adaptive,classWeight,flatWeight,Function.comp_def]

private theorem constraintRows_formula (w : Weight) (p : Nat) :
    flatWeight w (MldsaGkr.Ledger.frontMoves p) =
      productAmount w p + rowAmount w p + keccakAmount w p + linearAmount w p := by
  have ds : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.treeDepths) p =
      [p+13,p+9,p+7,p+12,p+6,p+10] := rfl
  have tri (n : Nat) : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.choose2) n = n*(n-1)/2 := rfl
  have pack : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.packBits) = 4 := rfl
  have rmfe : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.embeddingDegree) = 46 := rfl
  simp only [flatWeight,MldsaGkr.Ledger.frontMoves,productAmount,rowAmount,keccakAmount,linearAmount,
    layerAmount,treeWeight,ds,tri,pack,rmfe,
    show Data.productRhos = [13,9,7,12,6,10] by decide,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,Nat.choose_two_right,show keccakDepth=12 by decide,
    show keccakSegmentBits=1 by decide,show keccakLocalBits=11 by decide,show qkeccakSlotBits=6 by decide,
    Nat.add_comm 13 p,Nat.add_comm 9 p,Nat.add_comm 7 p,Nat.add_comm 12 p,Nat.add_comm 6 p,Nat.add_comm 10 p]
  norm_num1
  simp only [show max 5720 5159 = 5720 by decide,show MldsaGkr.Ledger.ceilLog2 25 = 5 by decide,
    show MldsaGkr.Ledger.ceilLog2 50 = 6 by decide,show MldsaGkr.Ledger.ceilLog2 1600 = 11 by decide,
    show 1+5=6 by decide,show grindingBits 6=0 by decide,show grindingBits 2=0 by decide,
    show grindingBits 3=0 by decide,show grindingBits 4=0 by decide,show grindingBits 1=0 by decide]
  simp +arith
  ; ring

private def corresponding : Verifier.Family → MldsaGkr.Ledger.Family
  | .eightButterflies => .eightButterflies | .fourButterflies => .fourButterflies | .oneButterfly => .oneButterfly | .pw => .pw

private def widths : Verifier.Family → List Nat
  | .pw => [340,2865,1112,759,522,364,261,190,146,116,94,87,51]
  | _ => [128,167,227,234,236,236,194,146,74]

private def extra : Verifier.Family → Nat | .eightButterflies => 3 | .fourButterflies => 2 | _ => 0

private theorem log_eq (x : Nat) : MldsaGkr.Ledger.ceilLog2 x = log2Ceil x := by
  unfold MldsaGkr.Ledger.ceilLog2 log2Ceil bitLength
  by_cases h : x≤1
  · simp [h,Nat.sub_eq_zero_of_le h]
  · simp [h,show x-1 ≠ 0 by lia]

private theorem family_formula (w : Weight) (p : Nat) (f : Family) :
    flatWeight w (MldsaGkr.Ledger.familyMoves p (corresponding f)) =
      gadgetAmount w (p+10+extra f) f (widths f) := by
  have kEq : MldsaGkr.Ledger.familyK (corresponding f) p = p+10+extra f := by
    cases f <;> change p+_ = p+10+_ <;> rw [Nat.add_assoc] <;> rfl
  have widthsEq : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.liveWidths) (corresponding f) = widths f := by
    cases f <;> rfl
  have select (i : Nat) : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.isSelection)
      (corresponding f) (i+1) = (f != .pw && i == 3) := by
    cases f <;> rfl
  simp only [flatWeight,MldsaGkr.Ledger.familyMoves,kEq,widthsEq,select,log_eq,
    gadgetAmount,List.map_cons,List.sum_cons,Nat.one_mul]
  congr 1
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨width,i⟩ _
  dsimp only [Function.comp_apply,layerWeight,layerAmount]
  split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero]
  all_goals first | rfl | ac_rfl

private theorem family_bill (w : Weight) (p : Nat) (f : Family) :
    Earns w (familyOps p f) (Tariff.family p f)
      (flatWeight w (MldsaGkr.Ledger.familyMoves p (corresponding f))) := by
  rw [family_formula]
  have bf : Data.butterfly.map List.length = widths .eightButterflies := by decide +kernel
  have pw : Data.pointwise.map List.length = widths .pw := by decide +kernel
  cases f <;> simp only [familyOps,Tariff.family,extra]
  all_goals
    convert gadget_bill w p _ _ _ using 2
    first | exact bf.symm | exact pw.symm

private theorem flat_append (w xs ys) :
    flatWeight w (xs++ys) = flatWeight w xs + flatWeight w ys := by
  simp [flatWeight]

theorem prefix_bill (w : Weight) {p} (lo : 4≤p) (b : Nat) :
    Earns w (prefixOps p ++ [.draw]) (frontCosts p b ++ [0])
      (classWeight w (frontPrices p) + w 15 (rootFee p b) + w 13 (2*b) + w 13 (4*b)) := by
  have outOfDomain := (pay w (by lia : 0<16+p) (by decide : 15≠0) (rootFee p b) (rootFee p b)).append
    (read w 1 (rootFee p b))
  have firstRing : Earns w ringOps (Tariff.copies ringOps (2*b)) (w 13 (2*b)) :=
    ⟨rfl,fun _ => rfl⟩
  -- Include the batching draw here. The last ring has already consumed its pending fee.
  have lastRing : Earns w (ringOps ++ [.draw]) (Tariff.copies ringOps (4*b) ++ [0]) (w 13 (4*b)) :=
    ⟨rfl,fun _ => rfl⟩
  have entry : Earns w (oodOps p) (Tariff.copies (oodOps p) (rootFee p b)) (w 15 (rootFee p b)) := by
    have len : (oodOps p).length = 1+(16+p)+1 := by simp [oodOps,Fits.workOps,draws,show Whir.oodGrindingBits=15 by decide] ; lia
    unfold Tariff.copies
    rw [len,List.replicate_add,List.replicate_add]
    simpa only [oodOps,show Whir.oodGrindingBits = 15 by decide,
      List.replicate_one,List.cons_append,List.nil_append,List.append_assoc,
      show reads 1 = [.read] by rfl,Nat.add_zero] using outOfDomain
  have initial : Earns w (initialOps p) (List.replicate 5 0) 0 := ⟨rfl,fun _ => rfl⟩
  have family := family_bill w p
  have both := initial.append entry |>.append (product_bill w p)
    |>.append (row_bill w p) |>.append (keccak_bill w lo)
    |>.append (family .eightButterflies) |>.append (family .fourButterflies)
    |>.append (family .oneButterfly) |>.append (family .pw) |>.append (linear_bill w p)
    |>.append firstRing |>.append lastRing
  convert both using 1
  · simp [prefixOps,initialOps,reduceOps,List.append_assoc]
  · simp [frontCosts,coverFees_stages,pairCosts,List.append_assoc]
  · simp only [frontPrices,adaptive_weight,List.flatMap_cons,List.flatMap_nil,flat_append,
      constraintRows_formula,corresponding,show flatWeight w [] = 0 by rfl,
      Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

end MldsaGkr.Census
