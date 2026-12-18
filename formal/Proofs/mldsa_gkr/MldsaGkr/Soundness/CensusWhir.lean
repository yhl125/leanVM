import MldsaGkr.Soundness.CensusOpening
import MldsaGkr.Soundness.CensusPrices

namespace MldsaGkr.Census

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Sound

open LeanVM.Protocol.Whir.Params

private theorem mapped (f : Level → Nat) {s : Schedule p} {i v ls}
    (tail : s.levels.drop i = v::ls) : (s.levels[i]?.map f).getD 0 = f v := by
  rw [←List.head?_drop,tail]
  rfl

private theorem code_at {s : Schedule p} {i v ls first mu rate}
    (tail : s.levels.drop i = v::ls) (hc : check first mu rate (v::ls) = true) :
    (codes s i).κ = (levelCert v).κ ∧ (codes s i).A = (levelCert v).thrHi ∧
    (codes s i).n = (levelCert v).n ∧ (codes s i).listMax = listAt v := by
  have atI : s.levels[i]? = some v := by rw [←List.head?_drop,tail]; rfl
  have eq : codes s i = mkCode (levelCert v) (levelConfig v).fold := by
    simp only [codes,witnessCodes,config,List.getD_eq_getElem?_getD,List.getElem?_map,atI]
    rfl
  obtain ⟨e1,_,e3,e4,_,e6⟩ := code_facts (ℓ := (levelConfig v).fold) (check_level hc).hR
  rw [eq]
  exact ⟨e1,e3,e4,e6⟩

private theorem fold_at {s : Schedule p} {i v ls} (tail : s.levels.drop i = v::ls)
    (pos : 1≤listAt v) : levelCost s i 0 = foldPrice v := by
  change max 2 ((s.levels[i]?.map foldPrice).getD 0) = foldPrice v
  rw [mapped foldPrice tail]
  apply max_eq_right
  exact (show 2 ≤ 2 * listAt v by omega).trans (Nat.le_add_right ..)

private theorem nextList (f : Level → Nat) (x : Level) (xs : List Level) :
    ((x::xs).head?.map f).getD 0 = f x := rfl

private theorem q_folds (k : Nat) : (List.replicate k foldOps).flatten.count .query = 0 := by
  simp [List.count_flatten,show foldOps.count .query = 0 by decide]

private theorem OpeningBill.before {s : Schedule p} {w i j os a ts b}
    (front : OpeningBill s w i os a) (tail : OpeningBill s w j ts b)
    (step : i + os.count .query = j := by
      simp [q_folds,reads,draws,List.count_replicate,Fits.workOps,
        Whir.queryGrindingBits]) :
    OpeningBill s w i (os++ts) (a+b) := by
  apply front.seq
  rwa [step]

private theorem open_commit (s : Schedule p) (w i ht width) {c : Nat} (hc : 0<c) :
    OpeningBill s w i ([.commit ht width] ++ draws c) (w 0 (levelCost s i 1)) := by
  unfold OpeningBill
  rw [List.singleton_append,openingFees]
  exact pay_moves w (o:=.commit ht width) rfl (draws_move c) (by simp [draws,Nat.ne_of_gt hc])
    (fees_length ..).symm _

theorem levels_weight (s : Schedule p) (w : Weight) {ls first rate done i}
    (tail : s.levels.drop i = ls) (checked : check first (16+p-done) rate ls = true) :
    OpeningBill s w i (whirOps (16+p) done (config (⟨ls⟩ : Schedule p))) (classWeight w (levelPrices ls)) := by
  induction ls generalizing first rate done i with
  | nil => contradiction
  | cons lv ls ih =>
    obtain ⟨c,r,k,a,t,e,z⟩ := lv
    have geom := ((Bool.and_eq_true _ _).mp checked).1
    simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at geom
    obtain ⟨_,hm,_,_,_,pos,_,_,_,thr,_,_,_,hL,_⟩ := geom.1.1
    have dim : 16+p-(done+k)=c := by lia
    obtain ⟨hk,ha,hn,_⟩ := code_at tail checked
    have kEq : (codes s i).κ = c := hk
    have aEq : (codes s i).A = a := ha.trans thr.symm
    have nEq : (codes s i).n = 2^(c+r) := hn
    have cfg : (config s).drop i = ⟨k,r,t⟩ :: config (⟨ls⟩ : Schedule p) := by
      rw [config,←List.map_drop,tail]
      rfl
    let count := chunks (c+r) t t
    have folds := open_folds s w i k
    rw [fold_at tail hL] at folds
    cases ls with
    | nil =>
      have amount : levelCost s i 17 = queryPrice (2^(c+r)) a t 0 := by
        simp only [levelCost,nEq,aEq,cfg]
        rfl
      have last : levelCost s (i+1) 0 = 2 := by
        have empty : s.levels[i+1]? = none := by rw [←List.head?_drop,←List.drop_drop,tail]; rfl
        simp only [levelCost,empty]
        rfl
      have inputs := folds.before (open_reads s w i (2^c))
      have paid := inputs.before (query_group s w i count false)
      have whole := paid.before (open_rounds s w (i+1) c)
      rw [amount,last] at whole
      simpa only [config,List.map_cons,List.map_nil,levelConfig,whirOps,dim,levelPrices,classWeight,count,
          List.append_assoc,Nat.add_assoc,List.nil_append,List.cons_append,List.map_cons,List.sum_cons,
          List.sum_nil,one_mul,Nat.add_zero,Bool.false_eq_true,ite_false,ite_true,List.isEmpty_nil,Option.map_none,
          List.head?_nil,Option.getD_none] using whole
    | cons next rest =>
      have nextCheck := check_tail checked
      have tail' : s.levels.drop (i+1) = next::rest := by rw [←List.drop_drop,tail]; rfl
      have list := (code_at tail' nextCheck).2.2.2
      have outOfDomain : levelCost s i 1 = pairs (listAt next) * c := by
        simp only [levelCost,kEq,list,Nat.choose_two_right]
        rfl
      have amount : levelCost s i 17 = queryPrice (2^(c+r)) a t (listAt next) := by
        have nonempty : (config (⟨next::rest⟩ : Schedule p)).isEmpty = false := rfl
        simp only [levelCost,nEq,aEq,cfg,list,List.tail_cons,nonempty,Bool.false_eq_true,ite_false]
        rfl
      have restBill := ih (first:=false) (rate:=r+3) (done:=done+k) tail' (dim.symm ▸ nextCheck)
      let sh := (levelHeight c (levelConfig next), 3*2^(levelConfig next).fold)
      have entry := (open_commit s w i sh.1 sh.2 pos).before (open_reads s w i 1)
      have paid := (folds.before entry).before (query_group s w i count true)
      have whole := paid.before restBill
      rw [outOfDomain,amount] at whole
      rw [levelPrices,nextList listAt]
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      rw [config,List.map_cons,List.map_cons,show levelConfig (c,r,k,a,t,e,z) = ⟨k,r,t⟩ by rfl]
      rw [whirOps,dim]
      have swap (f q u x : Nat) : f + q + u + x = f + (u+0) + q + x := by omega
      rw [classWeight_append,classWeight_append]
      simp only [classWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero]
      rw [swap]
      unfold classWeight at whole
      simp only [config,List.map_cons,List.append_assoc,sh,count,reads,List.replicate_one,
        List.cons_append,List.nil_append,ite_true] at whole ⊢
      exact whole

end MldsaGkr.Census
