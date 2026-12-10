import MldsaGkr.Soundness.Opening
import MldsaGkr.Proof.Opening.Budgets

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open scoped ENNReal

def levelCost (s : Schedule p) (i grind : Nat) : Nat :=
  let P := codes s i
  let next := codes s (i+1)
  let rest := (config s).drop i
  match grind with
  | 7 => 1024
  | 15 => next.listMax.choose 2 * P.κ
  | 17 => queryPrice P.n P.A ((rest.head?.map (·.queries)).getD 0)
      (if rest.tail.isEmpty then 0 else next.listMax)
  | _ => 2

noncomputable def levelCap (s : Schedule p) (i g : Nat) := rawError (levelCost s i g)

private theorem query_ceiling (P : LevelCode) (t next : Nat) :
    eQuery P t + rawError ((t+1)*next) ≤ rawError (queryPrice P.n P.A t next) := by
  apply MldsaGkr.Proof.Opening.query_le
  · unfold queryPrice
    rw [Nat.add_sub_cancel]
    let d := P.n^t
    let x := 2^128*(P.A-1)^t
    have pos : 0<d := by dsimp [d]; positivity
    have rem := Nat.mod_lt (x+d-1) pos
    have div := Nat.mod_add_div (x+d-1) d
    rw [Nat.mul_comm d] at div
    rw [Nat.mul_comm ((P.A-1)^t)]
    change x ≤ (x+d-1)/d*d
    lia
  · exact Nat.le_add_left _ _

private theorem outOfDomain_cost (P P' : LevelCode) :
    eOod P P' = rawError (P'.listMax.choose 2 * P.κ) := by
  by_cases pos : 1 ≤ P.κ
  · exact Params.eOod_eq pos
  · simp [eOod,rawError,show P.κ=0 by lia]

private theorem ladder_prices (s : Schedule p) : ∀ (cfg : List LeanVM.Parameters.Whir.Level) i,
    (config s).drop i = cfg → Priced.LadderPrices (levelCap s) (codes s) i cfg
  | [],_,_ => trivial
  | [lv],i,eq => by
    simpa [Priced.LadderPrices,levelCap,levelCost,eq,rawError] using query_ceiling (codes s i) lv.queries 0
  | lv::next::rest,i,eq => by
    refine ⟨(outOfDomain_cost _ _).le,?_,ladder_prices s (next::rest) (i+1) ?_⟩
    · simpa only [levelCap,levelCost,eq,List.tail_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,eLam,rawError,
        List.head?_cons,Option.map_some,Option.getD_some] using
        query_ceiling (codes s i) lv.queries (codes s (i+1)).listMax
    · simpa [List.drop_drop,Nat.add_comm] using congrArg (List.drop 1) eq

theorem stacked_price {s : Schedule p} (hs : Checked p s) (cs : List StackClaim) (hm Bad) :
    Priced (levelCap s) 0 (stackedSpec hs cs hm Bad) := by
  unfold MldsaGkr.stackedSpec
  apply Priced.congr
  apply Priced.mono
  apply Priced.bindFit (Fits.check _) (j := 0) rfl (Priced.noMove (Priced.checkNoMove _).noMove)
  intro
  apply Priced.bindFit Fits.sample (j := 0) rfl (Priced.noMove noMoves_sampleE.noMove)
  intro
  apply Priced.mono
  apply Priced.levels
  · intro i j
    exact MldsaGkr.Proof.Opening.fold_of_code _ j
  · intro i
    exact le_rfl
  · exact ladder_prices s _ 0 rfl

end MldsaGkr
