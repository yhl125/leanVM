import MldsaGkr.Proof.Protocol.FixedWeights
import MldsaGkr.Proof.Protocol.SelectionLayer
import MldsaGkr.Proof.Protocol.Projection

namespace MldsaGkr.Proof.Protocol
open LeanVM (log2Ceil)
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

private theorem pack_initial {k live n : Nat} (L : Fin live → Gate n) (B : Predecessor k n)
    (a : Fin live → E) (r : Fin k → E) (s : E) :
    weighted (fun i b => if b then r i else 1-r i)
      (products (packWeights a) ∘ packRows L B s) = (honest L B r a).eval s :=
  pack_start L B s r a (fun _ => ⟨0,0,0⟩)

private theorem pack_to_position {k live n : Nat} (L : Fin live → Gate n) (B : Predecessor k n)
    (a : Fin live → E) (r : Fin k → E) (s : E) :
    products (packWeights a) (folded bindPairs r (packRows L B s)) =
      ∑ b, gateValue (kappa s) (localRows L B s r a b) := by
  simpa only [truth,weighted,Cubic.coord,Finset.prod_const_one,one_mul,Function.comp_apply] using
    pack_finish L B s r a (fun _ => ⟨0,0,0,0⟩)

/-- A full fixed layer checks the 47 coefficients, binds both tables, and returns a physical predecessor claim. -/
def fixedLayerSpec (T : ℝ≥0∞) (hT : rawError 2 + T ≤ εmsg) {k live n} (L : Fin live → Gate n) (B : Predecessor k n)
    (c : Claim E k live) (carry : Prop) (dim : log2Ceil live = Nat.clog 2 live) :
    Spec (fixedLayer n ((List.ofFn L).map wireGate) (wireClaim c))
      (fun _ => carry ∨ c.value ≠ incoming L B c.point c.weights c.mu)
      (fun out _ => ∃ next : Claim E k n, out = wireClaim next ∧
        (carry ∨ next.value ≠ next.trueValue B)) εmsg 0 T := by
  let pre := carry ∨ c.value ≠ incoming L B c.point c.weights c.mu
  have cap : rawError 92 ≤ εmsg := raw_le (by decide)
  unfold fixedLayer
  simp only [wireClaim,List.length_map,List.length_ofFn,dim]
  apply (readNSuccSpec (fun _ => pre) (fun _ _ h => h) cap 46).bind'
  intro prod
  by_cases hl : prod.length = 47
  · let m := fun i : Fin 47 => prod.getD i.val 0
    have mv : List.ofFn m = prod := ofFn_getD hl
    rw [←mv,gadget_projection]
    by_cases pass : wireProjection c.mu m = c.value
    · simp only [require,pass,ite_true]
      simp only [grindingBits,grindProofOfWork,ite_true,VerifierProgram.ret_bind,VerifierProgram.bind_eq]
      apply ((gadgetEmbeddingSpec carry L B c.point c.weights c.mu m c.value pass).mono
        (fun _ h => h.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      intro t
      let s := keccakLayerPoint t
      apply ((gadgetPackRoundsSpec (packWeights c.weights) c.point (packRows L B s)
        (polyEval (List.ofFn m) s) carry).mono (fun _ h => h.imp_right (by
          intro ne eq
          exact ne (eq.trans (pack_initial L B c.weights c.point s)))) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      rintro ⟨rs,y⟩
      let r := fun i : Fin k => rs.getD i.val 0
      apply ((gadgetPositionRoundsSpec (kappa s) (localRows L B s r c.weights) y carry).frame
        (fun _ => rs.length = k) (fun _ _ h => h)).mono (fun _ h => ⟨h.1,h.2.imp_right (by
          rw [←pack_to_position]; exact id)⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind'
      rintro ⟨us,v⟩
      let u := fun i : Local live => us.getD i.val 0
      let P := rs.length = k ∧ us.length = Nat.clog 2 live ∧
        (carry ∨ v ≠ gateValue (kappa s) (folded PositionRow.bind u (localRows L B s r c.weights)))
      apply (Spec.readE (Post := fun _ _ => P) (fun _ _ h => h) (T := 0) zero_le).bind'
      intro z
      apply (Spec.readE (Post := fun _ _ => P) (fun _ _ h => h) (T := 0) zero_le).bind'
      intro x
      apply (Spec.readE (Post := fun _ _ => P) (fun _ _ h => h) hT).bind'
      intro y
      let sent : Fin 3 → E := ![z,x,y]
      by_cases U : us.length = Nat.clog 2 live
      · have uv : List.ofFn u = us := ofFn_getD U
        have de : dot (eqKernel us) (List.ofFn c.weights) = localWeight c.weights u :=
          (congrArg (fun w => dot (eqKernel w) (List.ofFn c.weights)) uv.symm).trans (fixed_local_weight c.weights u)
        simp only [de,gadget_kappa (keccakLayerPoint t)]
        by_cases chk : localWeight c.weights u * (kappa (keccakLayerPoint t) * z + x*y) = v
        · simp only [chk,ite_true]
          apply ((gadgetOperandSpec T carry (kappa s) (localWeight c.weights u) v sent
            (actual L B s r u) chk).frame (fun _ => rs.length = k) (fun _ _ h => h)).mono
            (fun _ h => ⟨h.1,h.2.2.imp_right (fun ne eq => ne (eq.trans (pos_finish L B s r c.weights u).symm))⟩)
            (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind'
          intro β
          apply (Spec.ret _).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
          rintro _ ⟨hr,hw⟩
          refine ⟨⟨z + β*(x+β*y),r,laneWeight s,newWeights L u β⟩,?_,?_⟩
          · rw [←uv,fixed_weights L u β,gadget_laneWeights (keccakLayerPoint t)]
            have er : List.ofFn r = rs := ofFn_getD hr
            simp only [er,s]
          · exact hw.imp_right (fun ne e => ne (e.trans (transpose_eval L B s r u β).symm))
        · simp only [chk,ite_false]
          exact Spec.fail.mono (fun _ h => h) (fun _ _ h => h) le_rfl zero_le le_rfl
      · exact Spec.dead.mono (fun _ h => U h.2.1) (fun _ _ h => h) le_rfl zero_le le_rfl
    · simp only [require,pass,ite_false]
      exact Spec.fail.mono (fun _ h => h) (fun _ _ h => h) le_rfl zero_le le_rfl
  · exact Spec.dead.mono (fun _ h => hl h.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end
end MldsaGkr.Proof.Protocol
