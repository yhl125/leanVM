import MldsaGkr.Proof.Protocol.ProductPrice
import MldsaGkr.Proof.Protocol.Indexed.Tariff
import MldsaGkr.Proof.Protocol.Indexed.PriceTactics

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Bridge.Sets (Stack)
open MldsaGkr.Reduction
open Reduction.ProductDescent (Tree)
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable (p : Params) (hp : Wide p) {d : Nat}

-- At level j the shared proof charges j cubic bindings and one pair blend.
alias levelsBill := Protocol.levelsBill
alias levelsLength := Protocol.levelsLength

theorem walkBill {t} {T : ℝ≥0∞} {hT : rawError 1 + T ≤ εmsg} (le : T ≤ rawError t)
    (g : Stack (2^d)) (β : E) (ts : List (Tree × E)) (carry : Prop) :
    Meter.Bill ((localSpec% Physical.Product Physical.walkSpec) p g T hT β ts carry)
      (Protocol.Tariff.trees d t (ts.map fun item => Reduction.Sets.rowLog p item.1)) := by
  induction ts generalizing carry with
  | nil => exact Meter.noMoves (.ret _)
  | cons item ts ih =>
    obtain ⟨r,v⟩ := item
    unfold_meter
    dsimp only []
    apply Meter.cast
    · exact List.mapM_cons
    · rw [List.map_cons (f := fun item : Tree × E => Reduction.Sets.rowLog p item.1)]
      delta Protocol.Tariff.trees
      rw [Protocol.Tariff.withTail,List.length_map]
      refine Meter.seq (productLevelFit _ ([],v)) (levelsLength ..)
        (Meter.mono (levelsBill (nextCost_le le ts.length) ..)) ?_
      intro c _
      exact Meter.noTail (Meter.mono (ih _)) (fun _ => .ret _)

theorem checkedRootsBill (hd : d ≤ 23) (g : Stack (2^d)) (β : E) (carry : Prop)
    (ready : ¬carry → Physical.Ready p g) (roots : List E) (hs : roots.length=6) :
    Meter.Bill ((localSpec% Physical.Product Physical.checkedRoots) p hp g hd β carry ready roots)
      (Protocol.Tariff.trees d (Tariff.rowMix (variant p hp) d)
        (Verifier.Sets.Data.productRhos (variant p hp))) := by
  iterate 6
    rcases roots with _ | ⟨_,roots⟩ <;> simp at hs
  have nil : roots=[] := List.length_eq_zero_iff.mp (by simpa using hs)
  subst roots
  unfold_meter
  dsimp only []
  meter_choose rfl
  meter_cast
  apply Meter.preCheck
  intro _ _
  apply Meter.noTail
  · have order : Verifier.Sets.Data.productRhos (variant p hp) =
        ProductDescent.tables.map (Reduction.Sets.rowLog p) := by rcases hp with rfl|rfl <;> rfl
    rw [order]
    apply walkBill
    exact le_rfl
  · exact fun _ => .ret _

theorem fixedProductBill (g : Stack (2^d)) (hd : d ≤ 23) (carry ready) :
    Meter.Bill (Physical.fixedProductSpecAll p hp g hd carry ready) (Tariff.product (variant p hp) d) := by
  delta Physical.fixedProductSpecAll Tariff.product
  apply Meter.preSample
  intro β
  change Meter.Bill _ (List.replicate (reads 6).length 0 ++ _)
  refine Meter.prefixRate (Fits.reads 6) (Meter.runReadsSucc _ _ _ 0 5 zero_le) ?_
  exact checkedRootsBill p hp hd g β carry ready

theorem productBill (n : Verifier.Sets.Subject (variant p hp)) (hd d base pending ready) :
    Meter.Bill (Physical.productSpec p hp n hd d base pending ready) (Tariff.product (variant p hp) n.depth) := by
  delta Physical.productSpec
  meter_winner <;> apply fixedProductBill

end
end MldsaGkr.Proof.Protocol.Indexed
