import MldsaGkr.Soundness.Opening
import MldsaGkr.Proof.Opening.Budgets

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params
open scoped ENNReal

def levelCost (s : Schedule p) (i key : Nat) : Nat :=
  let P := codes s i
  let next := codes s (i+1)
  let rest := (config s).drop i
  match key with
  | 1 => next.listMax.choose 2 * P.κ
  | 17 => queryPrice P.n P.A ((rest.head?.map (·.queries)).getD 0)
      (if rest.tail.isEmpty then 0 else next.listMax)
  | _ => max 2 ((s.levels[i]?.map foldPrice).getD 0)

noncomputable def levelCap (s : Schedule p) (i g : Nat) := rawError (levelCost s i g)

private theorem query_ceiling (P : LevelCode) (t next : Nat) :
    eQuery P t + rawError ((t+1)*next) ≤ rawError (queryPrice P.n P.A t next) := by
  apply MldsaGkr.Proof.Opening.query_le
  · unfold queryPrice
    rw [Nat.add_sub_cancel]
    let d := P.n^t
    let x := 2^192*(P.A-1)^t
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

private theorem mca_cast {P Q : LevelCode} {ε : ENNReal} (h : P = Q)
    (e : RoundBounds P ε = RoundBounds Q ε) (r : RoundBounds Q ε) :
    (e.mpr r).mca = r.mca := by subst Q; rfl

private theorem mca_mk {κprev : Nat} {c : Cert} {cfg : LeanVM.Parameters.Whir.Level}
    (F : LevelFacts κprev c cfg) : (roundBoundsMk F).mca = c.excHi := by
  rw [roundBoundsMk, mca_cast (mkCode_eq F.hR)]

private theorem mca_at {s : Schedule p} (hs : Checked p s) (i : Nat)
    (hi : i < (config s).length) (hj : i < (witnessCodes s).length) :
    (roundBounds hs i).mca = (witnessCodes s)[i].excHi := by
  rw [roundBounds,dite_eq_left hi,mca_cast (codes_at hj hi),mca_mk]

private theorem fold_at {s : Schedule p} (hs : Checked p s) (i : Nat) (hi : 1 ≤ (codes s i).ℓ) :
    eFold (codes s i) (roundBounds hs i).mca ≤ levelCap s i 0 := by
  have hc : i < (config s).length := by
    by_contra! bad
    rw [codes_zero bad] at hi
    omega
  have cs := chain_levelFacts _ _ _ (chain_checked hs)
  have hw : i < (witnessCodes s).length := by rw [cs.1]; exact hc
  have hl : i < s.levels.length := by simpa [config] using hc
  obtain ⟨_, F⟩ := cs.2 i hw hc
  rw [mca_at hs i hc hw,codes_at hw hc,eFold, (code_facts F.hR).2.2.2.2.2, mkCode_eq F.hR]
  apply ENNReal.div_le_div_right
  apply Nat.cast_le.mpr
  apply le_trans _ (le_max_right 2 ((s.levels[i]?.map foldPrice).getD 0))
  rw [List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  simp only [config,witnessCodes,List.getElem_map]
  rfl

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
  · exact fold_at hs
  · intro i
    apply ENNReal.div_le_div_right
    exact_mod_cast le_max_left 2 ((s.levels[i]?.map foldPrice).getD 0)
  · exact ladder_prices s _ 0 rfl

end MldsaGkr
