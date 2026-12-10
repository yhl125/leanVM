import MldsaGkr.Soundness.Queries
import MldsaGkr.Verifier.Commitments

namespace MldsaGkr
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

def withinNonce : Op → Bool | .work k => decide (k ≤ 64) | _ => true

private theorem opening_nonce (mu done : Nat) (levels : List Whir.Level) :
    (whirOps mu done levels).all withinNonce = true := by
  have read (k) : (reads k).all withinNonce = true := by simp [reads,withinNonce]
  have draw (k) : (draws k).all withinNonce = true := by simp [draws,withinNonce]
  have roundsOk (w n) : (rounds w n).all withinNonce = true := by simp [rounds,read,withinNonce]
  have fold : foldOps.all withinNonce = true := by decide
  have query : (Fits.workOps Whir.queryGrindingBits).all withinNonce = true := by decide
  have outOfDomain : (Fits.workOps Whir.oodGrindingBits).all withinNonce = true := by decide
  induction levels generalizing done with
  | nil => rfl
  | cons lv rest ih =>
    rw [whirOps.eq_def]
    cases rest <;> simp [read,draw,roundsOk,fold,outOfDomain,query,ih,withinNonce]

theorem full_fits {n s d} (hs : Checked (depth n) s) :
    Fits (fun _ => True) (prefixOps (depth n) ++ [Op.draw] ++ whirOps (16+depth n) 0 (config s))
      (program n s d) := by
  rw [program_plain,List.append_assoc]
  refine (front_fits n s hs d).seq fun cs _ => ?_
  apply Fits.lastSeq (Q := fun _ => True)
  · unfold plainOpening
    exact (Fits.check _).seq fun _ _ => Fits.sample.seq fun r _ => whirFit (16+depth n) _ _ (config s) 0 ⟨_,[],[]⟩
  · exact fun _ _ => Fits.pure _ trivial

theorem nonce_cap {n s d h} (hs : Checked (depth n) s) (hr : (program n s d).Reachable h) : grindBits h ≤ 64 := by
  obtain ⟨q,ha⟩ := reachedAfter hr
  obtain ⟨t,ht,_⟩ := (full_fits hs).history ha
  have all : (prefixOps (depth n) ++ [Op.draw] ++ whirOps (16+depth n) 0 (config s)).all withinNonce = true := by
    have red := reductions_all (depth n) (checked_depth_le hs) withinNonce rfl rfl (fun k hk => decide_eq_true hk)
    simp [prefixOps,reads,opening_nonce,red,withinNonce]
  cases e : h.getLast? with
  | none => simp [grindBits,e]
  | some last =>
    cases last <;> simp only [grindBits,e,Nat.zero_le]
    rename_i bits
    have inc := List.prefix_append (h.map EvOp) t
    rw [ht] at inc
    have occ : EvOp (Ev.grind bits) ∈ h.map EvOp := List.mem_map_of_mem (f:=EvOp) (List.mem_of_getLast? e)
    exact of_decide_eq_true (List.all_eq_true.mp all _ (inc.subset occ))

end MldsaGkr
