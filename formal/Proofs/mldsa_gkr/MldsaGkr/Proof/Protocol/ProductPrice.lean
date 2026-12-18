import MldsaGkr.Proof.Protocol.Tariff
import MldsaGkr.Proof.Protocol.PriceTactics
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction ProductTreeStep MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
open scoped ENNReal
noncomputable section
theorem cofactorRate (carry : Prop) (rs : List E) (a b : Table E) (claim : E) :
    Meter.Rate ((localSpec% Product cofactorSpec) carry rs a b claim) 3 := by
  induction rs generalizing a b claim with
  | nil => exact Meter.noMoves (.ret _)
  | cons r rs ih =>
    unfold_meter
    dsimp only []
    apply Meter.cast
    · simp [sumcheck,sumcheckRoundPoly,readScalars,
        sumE,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
    · apply Meter.uniform (Meter.read _ zero_le)
      intro u _ _
      apply Meter.uniform (Meter.read _ le_rfl)
      intro v _ _
      apply Meter.uniform (Meter.noMoves LeanVM.Protocol.Whir.Sound.noMoves_sampleE)
      intro c _ _
      apply Meter.noTail (ih _ _ _)
      exact fun _ => .ret _
theorem levelsBill {T : ℝ≥0∞} {t hT} (le : T ≤ rawError t) (carry : Prop) (table : Table E) (n : Nat) (pt : List E) (v : E) :
    Meter.Bill (productLevelsSpec T hT carry table n pt v) (Tariff.levels t n pt.length) := by
  induction n generalizing pt v with
  | zero => exact Meter.noMoves (.ret _)
  | succ n ih =>
    rw [productLevelsSpec,Tariff.levels,List.append_assoc]
    have fit := sumcheckFit 3 (by decide) (by decide) v (pt.map some)
    simp only [List.length_map] at fit
    refine Meter.prefixRate fit (Meter.mono (cofactorRate ..)) ?_
    rintro ⟨x,c⟩ hx
    apply Meter.preRead zero_le
    intro l
    apply Meter.preRead (addCost_le _ (nextCost_le le n))
    intro u
    apply Meter.preCheck
    intro _ _
    apply Meter.preSample
    intro y
    change Meter.Bill _ (Tariff.levels t n (pt.length+1))
    simpa only [List.length_cons,hx] using ih (y::x) (l+y*(l+u))

theorem levelsLength (t n k : Nat) : (Tariff.levels t n k).length = (productOps n k).length := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [Tariff.levels,productOps,Tariff.copies,reads,ih,Nat.add_assoc]

theorem walkBill {p t} {T : ℝ≥0∞} {hT : rawError 1 + T ≤ εmsg} (le : T ≤ rawError t) (g : Stack (2^p)) (β : E)
    (ts : List (MldsaGkr.Bridge.PhysicalProducts.Table × E)) (carry : Prop) :
    Meter.Bill ((localSpec% Product walkSpec) T hT g β ts carry)
      (Tariff.trees p t (ts.map fun item => Physical.rowLog item.1)) := by
  induction ts generalizing carry with
  | nil => exact Meter.noMoves (.ret _)
  | cons item ts ih =>
    obtain ⟨t,v⟩ := item
    unfold_meter
    dsimp only []
    apply Meter.cast
    · exact List.mapM_cons
    · rw [List.map_cons (f := fun item : MldsaGkr.Bridge.PhysicalProducts.Table × E => Physical.rowLog item.1),
        Tariff.trees,Tariff.withTail,List.length_map]
      refine Meter.seq (productLevelFit _ ([],v)) (levelsLength ..)
        (Meter.mono (levelsBill (nextCost_le le ts.length) ..)) ?_
      intro c _
      exact Meter.noTail (Meter.mono (ih _)) (fun _ => .ret _)

theorem checkedRootsBill {p} (hp : p ≤ 53) (g : Stack (2^p)) (β : E) (carry : Prop)
    (roots : List E) (hs : roots.length=6) :
    Meter.Bill ((localSpec% Product checkedRoots) hp g β carry roots)
      (Tariff.trees p (14+p+456) Data.productRhos) := by
  iterate 6
    rcases roots with _ | ⟨_,roots⟩ <;> simp at hs
  have nil : roots=[] := List.length_eq_zero_iff.mp (by simpa using hs)
  subst roots
  unfold_meter
  dsimp only []
  apply Meter.preCheck
  intro _ _
  apply Meter.noTail
  · apply walkBill
    rw [rowLead, RowConstraints.batch_degree_value]
  · exact fun _ => .ret _

theorem fixedProductBill {p} (hp : p ≤ 53) (g : Stack (2^p)) (carry : Prop) :
    Meter.Bill (fixedProductSpecAll hp g carry) (Tariff.product p) := by
  unfold fixedProductSpecAll Tariff.product
  apply Meter.preSample
  intro β
  change Meter.Bill _ (List.replicate (reads 6).length 0 ++ _)
  refine Meter.prefixRate (Fits.reads 6) (Meter.runReadsSucc _ _ _ 0 5 zero_le) ?_
  exact checkedRootsBill hp g β carry

theorem productBill (n : Verifier.Subject) (hp : n.depth ≤ 53)
    (d : Verifier.Digest) (base : List Ev) (pending : Keccak.Candidate n → Prop) :
    Meter.Bill (productSpec n hp d base pending) (Tariff.product n.depth) := by
  unfold productSpec
  meter_winner <;> apply fixedProductBill

end
end MldsaGkr.Proof.Protocol

