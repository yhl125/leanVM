import MldsaGkr.Proof.Protocol.StageTargets
import MldsaGkr.Proof.Protocol.Physical.Gadget

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def laneSum {k w} (c : Claim E k w) (B : Predecessor k w) (v : Pack k) :=
  ∑ j, c.weights j * ∑ lane, FixedProjection.bitE (B v lane j) * c.mu lane

theorem true_pack {k w} (c : Claim E k w) (B : Predecessor k w) :
    c.trueValue B = ∑ v : Pack k, eqAt (List.ofFn c.point) v * laneSum c B v := by
  have coeff (v : Pack k) : packEq c.point v = eqAt (List.ofFn c.point) v := by
    simpa using (pack_eq_weight c.point ((address _).symm v)).trans (weight_eqAt ..)
  simp only [Claim.trueValue,scalar,column,laneSum,Finset.mul_sum,coeff]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro j _
  ring

private def stageBits {h t w} (c : Claim E (High h t) w) := ((List.ofFn c.point).drop (h+7)).take 3

private theorem stageBits_len {h t w} (c : Claim E (High h t) w) : (stageBits c).length = 3 := by
  simp [stageBits,High]; lia

def stageIndex (h v : Nat) : Fin 8 := ⟨(v/2^(h+7))%8,Nat.mod_lt _ (by decide)⟩

/-- A stage uses exactly the packs whose physical slot has these three high bits. -/
def stageValue {h t w} (c : Claim E (High h t) w) (B : Predecessor (High h t) w) (s : Fin 8) :=
  let pt := List.ofFn c.point
  ∑ v : Pack (High h t), if stageIndex h v.val = s then
    eqAt (pt.take (h+7)) v * eqAt (pt.drop ((h+7)+3)) ((v.val/2^(h+7))/8) * laneSum c B v else 0

private theorem stage_partition {h t w} (c : Claim E (High h t) w) (B : Predecessor (High h t) w) :
    c.trueValue B = ∑ s : Fin 8, eqAt (stageBits c) s * stageValue c B s := by
  let pt := List.ofFn c.point
  let a := pt.take (h+7)
  let b := stageBits c
  let d := pt.drop ((h+7)+3)
  have split : pt = a ++ (b ++ d) := by
    dsimp [a,b,d,stageBits,pt]
    rw [←List.drop_drop (i := 3) (j := h+7), List.take_append_drop, List.take_append_drop]
  have al : a.length = h+7 := by simp [a,pt,High]; lia
  have bl : b.length = 3 := stageBits_len _
  rw [true_pack]
  simp only [stageValue,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  change eqAt pt v * _ = eqAt b (stageIndex h v.val) * (eqAt a v * eqAt d _ * _)
  rw [split,eqAt_append,eqAt_append,al,bl]
  have mod := eqAt_mod b (v.val/2^(h+7))
  rw [bl] at mod
  rw [mod]
  change _ = eqAt b ((v.val / 2^(h+7))%8) * _
  ring

theorem dot_full {n} (xs vs : List E) (len : n = 2^xs.length) (hv : vs.length = n) :
    dot (eqKernel xs) vs = ∑ i : Fin n, eqAt xs i * vs.getD i.val 0 := by
  have eq := dot_eqKernel xs vs (hv.trans len).le
  rw [List.take_of_length_le (by rw [eqKernel_length,hv,len]),hv,←Fin.sum_univ_eq_sum_range] at eq
  exact eq

/-- A false final butterfly claim forces one of the eight actual linear consistency stage targets to be false. -/
theorem bf_target_false {h t w} {f : Verifier.Family} (bf : f ≠ .pw)
    (c : Claim E (High h t) w) (B : Predecessor (High h t) w) (vs : List E)
    (pass : targetsPass (4+h) f (wireClaim c) vs) (wrong : c.value ≠ c.trueValue B) :
    ∃ s : Fin 8, vs.getD s.val 0 ≠ stageValue c B s := by
  simp only [targetsPass,bf,ite_false,wireClaim,show 4+h-4 = h by lia] at pass
  by_contra! all
  apply wrong
  rw [←pass.2,stage_partition]
  change dot (eqKernel (stageBits c)) vs = _
  rw [dot_full _ _ (by simp [stageBits_len]) pass.1]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (all i)

theorem pw_target_false {h w} (c : Claim E (High h 1) w) (B : Predecessor (High h 1) w)
    (vs : List E) (pass : targetsPass (4+h) .pw (wireClaim c) vs) (wrong : c.value ≠ c.trueValue B) :
    vs.getD 0 0 ≠ c.trueValue B := by
  change vs = [c.value] at pass
  simpa [pass] using wrong

end
end MldsaGkr.Proof.Protocol.Physical
