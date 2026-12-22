import MldsaGkr.Verifier.Schedule
import MldsaGkr.Proof.Rom.Seeds
import LeanVM.Protocol.Verifier.Cost
import LeanVM.Protocol.Compile.Rom.Complete
import LeanVM.Protocol.Whir.Complete.Script

namespace MldsaGkr.Prover.Coins
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound (Moves moves_whirLevels_le)
open LeanVM.Protocol.Whir.Complete LeanVM.Prover OracleComp OracleSpec
open scoped ENNReal List

def ordinary : Op → Bool
  | .read | .draw => true
  | _ => false

def quarters (p : ℕ) :=
  4 + 2 + 4 * (reduceOps p).length + 4 + whirCost 35 (16+p) (config (generated p))

-- The reduction at any smaller depth is a sublist of the endpoint reduction.
private theorem flat_sub {α : Type} (xs : List α) {f g : α → List Op}
    (h : ∀ x, f x <+ g x) : xs.flatMap f <+ xs.flatMap g := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons x xs ih => exact (h x).append ih

private theorem rounds_sub {a b : ℕ} (w : ℕ) (h : a ≤ b) : rounds w a <+ rounds w b :=
  ((List.replicate_sublist_replicate _).mpr h).flatten

private theorem product_sub {a b : ℕ} (h : a ≤ b) (k : ℕ) : productOps a k <+ productOps b k := by
  induction a generalizing b k with
  | zero => simp [productOps]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact (List.Sublist.refl _).append (ih (by omega) _)

attribute [local irreducible] rounds productOps keccakLayerOps keccakOps gadgetOps
  Data.butterfly Data.pointwise Data.rowTemplates Data.productRhos in
private theorem reduction_sub {p q : ℕ} (h : p ≤ q) : reduceOps p <+ reduceOps q := by
  have draw {a b : ℕ} (h : a ≤ b) : draws a <+ draws b :=
    (List.replicate_sublist_replicate _).mpr h
  have gd {α : Type} (fam : Family) (ls : List (List α)) (ex : ℕ) :
      gadgetOps p fam ls ex <+ gadgetOps q fam ls ex := by
    simp only [gadgetOps,grindingBits]
    refine (((List.Sublist.refl _).append (draw (by omega))).append
      (List.Sublist.refl _)).append (flat_sub _ ?_) |>.append (List.Sublist.refl _)
    intro z
    split
    · exact List.Sublist.refl _
    · unfold fixedOps
      exact (((List.Sublist.refl _).append (rounds_sub _ (by omega))).append
        (List.Sublist.refl _)).append (List.Sublist.refl _) |>.append (List.Sublist.refl _)
  have kk : keccakOps p <+ keccakOps q := by
    simp only [keccakOps,grindingBits]
    have layer : keccakLayerOps (p+7-4+keccakSegmentBits) <+
        keccakLayerOps (q+7-4+keccakSegmentBits) := by
      unfold keccakLayerOps
      exact (((List.Sublist.refl _).append (rounds_sub _ (by omega))).append
        (List.Sublist.refl _)).append (List.Sublist.refl _) |>.append (List.Sublist.refl _)
    have rep (n : ℕ) : (List.replicate n (keccakLayerOps (p+7-4+keccakSegmentBits))).flatten <+
        (List.replicate n (keccakLayerOps (q+7-4+keccakSegmentBits))).flatten := by
      induction n with
      | zero => exact List.Sublist.refl _
      | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact layer.append ih
    repeat' first | exact rep _ | with_reducible apply List.Sublist.append | exact rounds_sub _ (by omega)
                  | exact draw (by omega) | exact List.Sublist.refl _
  simp only [reduceOps,oodOps,productPlan,rowOps,familyOps,linearOps,grindingBits]
  repeat' first | exact kk | with_reducible apply List.Sublist.append | exact gd _ _ _ | exact draw (by omega)
                | exact rounds_sub _ (by omega) | exact List.Sublist.refl _
  exact flat_sub _ fun _ ↦ product_sub (by omega) _

-- The table stores the residual and fold counts, hence also the initial dimension.
-- Check its row format once, independently of the batch count and script.
private def rowOK (ls : List Level) : Bool :=
  let mu := (ls.head?.map (fun v ↦ v.1 + v.2.2.1)).getD 0
  let cfg := ls.map levelConfig
  cfg.all (fun l ↦ l.queries != 0) && whirHeightsLE 35 mu cfg &&
    queryDepthsLE mu cfg && decide (whirCost 35 mu cfg ≤ 100000)

private theorem lookup_ok (rows : List (List Level)) (i : ℕ) (h : rows.all rowOK = true) :
    rowOK (rows.getD i []) = true := by
  by_cases hi : i < rows.length
  · exact List.all_eq_true.mp h _ (List.getD_mem hi)
  · rw [List.getD, List.getElem?_eq_none (by omega)]; rfl

theorem depth_pow {p : ℕ} (lo : 4 ≤ p) : depth (2^p) = p := by
  have h : 16 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  rw [depth,Nat.nextPowerOfTwo_eq_self ⟨p,rfl⟩, max_eq_right h,Nat.log2_two_pow]

private theorem dimension {p : ℕ} {s : Schedule p} (hs : Checked p s) :
    (s.levels.head?.map (fun v ↦ v.1 + v.2.2.1)).getD 0 = 16+p := by
  obtain ⟨_ | ⟨⟨c,r,k,a,t,e,ws⟩,rest⟩⟩ := s
  · contradiction
  · have h := ((Bool.and_eq_true _ _).mp hs).1
    simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.2.1.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem schedule_checks {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) :
    (reduceOps p).all ordinary = true ∧
    (config (generated p)).all (fun l ↦ l.queries != 0) = true ∧
    whirHeightsLE 35 (16+p) (config (generated p)) = true ∧
    queryDepthsLE (16+p) (config (generated p)) = true ∧
    quarters p ≤ 2^18 := by
  have ht : (reduceOps 24).all ordinary = true ∧ (reduceOps 24).length ≤ 30000 := by
    decide +kernel
  have hr : rowOK (generated p).levels = true := by
    unfold generated
    apply lookup_ok
    decide +kernel
  have hp := depth_pow lo
  have hs : Checked p (generated p) := by
    have hz : 40 + depth (2^p) ≤ 64 := by omega
    have h : Checked (depth (2^p)) (generated (depth (2^p))) :=
      (profile (2^p) (Nat.two_pow_pos p) hz).property
    rwa [hp] at h
  simp only [rowOK,dimension hs,Bool.and_eq_true,decide_eq_true_eq] at hr
  have sub := reduction_sub hi
  refine ⟨List.all_eq_true.mpr (fun o h ↦ List.all_eq_true.mp ht.1 _ (sub.subset h)),
    hr.1.1.1, hr.1.1.2, hr.1.2, ?_⟩
  have hw : whirCost 35 (16+p) (config (generated p)) ≤ 100000 := hr.2
  have := sub.length_le.trans ht.2
  unfold quarters
  omega

end MldsaGkr.Prover.Coins
