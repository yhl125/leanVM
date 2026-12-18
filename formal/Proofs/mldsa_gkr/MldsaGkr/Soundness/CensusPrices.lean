import MldsaGkr.Soundness.CensusGadget

namespace MldsaGkr.Census
open LeanVM (log2Ceil bitLength)
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def classWeight (w : Weight) (rows : List Price) :=
  (rows.map fun r => r.repetitions*w r.work r.numerator).sum

theorem classWeight_append (w xs ys) : classWeight w (xs++ys) = classWeight w xs + classWeight w ys := by
  simp [classWeight]

private def flatWeight (w : Weight) (ms : List (String × Nat × Nat)) :=
  (ms.map fun m => m.2.2*w 0 m.2.1).sum

private theorem adaptive_weight (w ms) : classWeight w (ms.map adaptive) = flatWeight w ms := by
  simp [grindingBits,adaptive,classWeight,flatWeight,Function.comp_def]

private theorem constraintRows_formula (w : Weight) (p : Nat) :
    flatWeight w (MldsaGkr.Ledger.frontMoves p) =
      w 0 (5720*2^p) + productAmount w p + rowAmount w p + (w 0 6 +
        keccakDepth * keccakLayerAmount w (p+7-4+keccakSegmentBits) +
        (p+7+qkeccakSlotBits)*w 0 2) + (22+p)*w 0 2 := by
  have ds : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.treeDepths) p =
      [p+13,p+9,p+7,p+12,p+6,p+10] := rfl
  have tri (n : Nat) : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.choose2) n = n*(n-1)/2 := rfl
  have pack : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.packBits) = 4 := rfl
  have rmfe : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.embeddingDegree) = 92 := rfl
  simp only [flatWeight,MldsaGkr.Ledger.frontMoves,productAmount,rowAmount,
    keccakLayerAmount,ds,tri,pack,rmfe,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,Nat.choose_two_right,show keccakDepth=12 by decide,
    show keccakSegmentBits=1 by decide,show keccakLocalBits=11 by decide,show qkeccakSlotBits=6 by decide,
    Nat.add_comm 13 p,Nat.add_comm 9 p,Nat.add_comm 7 p,Nat.add_comm 12 p,Nat.add_comm 6 p,Nat.add_comm 10 p]
  norm_num1
  simp only [show max 5720 5159 = 5720 by decide,show MldsaGkr.Ledger.ceilLog2 25 = 5 by decide,
    show MldsaGkr.Ledger.ceilLog2 50 = 6 by decide,show MldsaGkr.Ledger.ceilLog2 1600 = 11 by decide,
    show 1+5=6 by decide]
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

private def after (p : Nat) : Verifier.Family → Nat
  | .eightButterflies => p+19
  | .fourButterflies => p+17
  | .oneButterfly => p+16
  | .pw => 20+p+684

private def start (p : Nat) : Verifier.Family → Nat
  | .eightButterflies => p+20
  | .fourButterflies => p+19
  | .oneButterfly => p+17
  | .pw => p+16

private def layers (w : Weight) (p : Nat) (f : Verifier.Family) :=
  ((widths f).zipIdx.map (layerWeight w (p+10+extra f) f (after p f))).sum

private theorem family_formula (w : Weight) (p : Nat) (f : Family) :
    flatWeight w (MldsaGkr.Ledger.familyMoves p (corresponding f)) =
      w 0 (start p f) + layers w p f := by
  have kEq : MldsaGkr.Ledger.familyK (corresponding f) p = p+10+extra f := by
    cases f <;> change p+_ = p+10+_ <;> rw [Nat.add_assoc] <;> rfl
  have widthsEq : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.liveWidths) (corresponding f) = widths f := by
    cases f <;> rfl
  have select (i : Nat) : (pinSpec% MldsaGkr.Ledger.Shape MldsaGkr.Ledger.isSelection)
      (corresponding f) (i+1) = (f != .pw && i == 3) := by
    cases f <;> rfl
  have first : p+10+extra f+log2Ceil ((widths f).getLast?.getD 0) = start p f := by
    cases f <;> simp only [extra,start,Nat.add_assoc] <;> rfl
  have charge (i : Nat) : MldsaGkr.Ledger.operand p (corresponding f) i =
      2 + Tariff.nextCost i (Tariff.atTargets f (after p f)) := by
    cases f <;> simp [MldsaGkr.Ledger.operand,corresponding,Tariff.nextCost,Tariff.atTargets,after]
    split <;> rfl
  simp only [flatWeight,MldsaGkr.Ledger.familyMoves,kEq,widthsEq,select,log_eq,first,
    layers,List.map_cons,List.sum_cons,Nat.one_mul]
  congr 1
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨width,i⟩ _
  dsimp only [Function.comp_apply,layerWeight,layerAmount]
  split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero,charge]
  all_goals first | rfl | ac_rfl

private theorem family_bill (w : Weight) (p : Nat) (f : Family) :
    Section w (familyOps p f) (Tariff.family p f (after p f))
      (layers w p f + if f=.pw then 0 else w 0 (after p f)) := by
  have bf : Data.butterfly.map List.length = widths .eightButterflies := by decide +kernel
  have pw : Data.pointwise.map List.length = widths .pw := by decide +kernel
  cases f <;> simp only [familyOps,Tariff.family,layers,extra]
  · have h := gadget_bill w p .eightButterflies Data.butterfly 3 (after p .eightButterflies) (by decide)
    rw [bf] at h
    exact h
  · have h := gadget_bill w p .fourButterflies Data.butterfly 2 (after p .fourButterflies) (by decide)
    rw [bf] at h
    exact h
  · have h := gadget_bill w p .oneButterfly Data.butterfly 0 (after p .oneButterfly) (by decide)
    rw [bf] at h
    exact h
  · have h := gadget_bill w p .pw Data.pointwise 0 (after p .pw) (by decide)
    rw [pw] at h
    exact h

private theorem weight_append (w xs ys) :
    flatWeight w (xs++ys) = flatWeight w xs + flatWeight w ys := by
  simp [flatWeight]

theorem prefix_bill (w : Weight) {p} (lo : 4≤p) (b : Nat) :
    Earns w (prefixOps p ++ [.draw]) (frontCosts p b ++ [0])
      (classWeight w (frontPrices p) + w 0 (rootFee p b) + w 0 (6*b)) := by
  have entry : Earns w ((initialOps p ++ oodOps p) ++ [.draw])
      ((List.replicate 5 (rootFee p b) ++ Tariff.copies (oodOps p) (5720*2^p)) ++ [0])
      (w 0 (rootFee p b) + w 0 (5720*2^p)) := by
    have out := (read w 4 (rootFee p b)).append
      (boundary_draws w (o:=.commit (p+11) 64) rfl (by lia : 0<16+p) (rootFee p b) (5720*2^p))
    have h := out.append (lastReads w (by decide : 0<1) (5720*2^p))
    unfold Tariff.copies
    rw [show (oodOps p).length = (16+p)+1 by simp [oodOps,draws],List.replicate_add,
      show List.replicate 5 (rootFee p b) = List.replicate 4 (rootFee p b) ++ [rootFee p b] by rfl]
    simpa only [initialOps,oodOps,List.append_assoc,List.cons_append,List.nil_append,Nat.zero_add,
      show reads 1 = [.read] by rfl,List.replicate_one] using h
  have ring : Section w ringOps (Tariff.copies ringOps 0) 0 := Section.draw w 16
  have family := family_bill w p
  have both := entry.join (product_bill w p) |>.join (row_bill w p) |>.join (keccak_bill w lo)
    |>.join (family .eightButterflies) |>.join (family .fourButterflies)
    |>.join (family .oneButterfly) |>.join (family .pw) |>.join (linear_bill w p (6*b))
    |>.join ring |>.join ring
  convert both using 1
  · simp [prefixOps,initialOps,reduceOps,List.append_assoc]
  · simp [frontCosts,coverFees_stages,pairCosts,after,List.append_assoc]
  · simp only [frontPrices,adaptive_weight,List.flatMap_cons,List.flatMap_nil,weight_append,
      constraintRows_formula,←show corresponding .eightButterflies = .eightButterflies from rfl,
      ←show corresponding .fourButterflies = .fourButterflies from rfl,
      ←show corresponding .oneButterfly = .oneButterfly from rfl,←show corresponding .pw = .pw from rfl,
      family_formula,show flatWeight w [] = 0 by rfl, start, after, keccakAmount, linearAmount]
    simp only [reduceCtorEq,ite_true,ite_false,Nat.add_zero]
    ac_rfl

end MldsaGkr.Census
