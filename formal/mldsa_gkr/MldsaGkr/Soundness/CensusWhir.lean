import MldsaGkr.Soundness.CensusOpening
import MldsaGkr.Soundness.CensusPrices

namespace MldsaGkr.Census

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Sound

private theorem code_at {s : Schedule p} {i c r k a t ws ls} (tail : s.levels.drop i = (c,r,k,a,t,ws)::ls)
    (height : c+r≤64) (pos : 1≤r) : codes s i = ⟨c,r,k,a,height,pos⟩ := by
  have atI : s.levels[i]? = some (c,r,k,a,t,ws) := by rw [←List.head?_drop,tail]; rfl
  unfold codes witnessCodes
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,atI]
  exact Whir.Params.mkCode_eq (lv:=(c,r,k,a,ws)) ⟨height,pos⟩

private theorem q_folds (k : Nat) : (List.replicate k foldOps).flatten.count .query = 0 := by
  simp [List.count_flatten,show foldOps.count .query = 0 by decide]

private theorem OpeningBill.before {s : Schedule p} {w i j os a ts b}
    (front : OpeningBill s w i os a) (tail : OpeningBill s w j ts b)
    (step : i + os.count .query = j := by
      simp [q_folds,reads,draws,List.count_replicate,Fits.workOps,
        Whir.queryGrindingBits,Whir.oodGrindingBits]) :
    OpeningBill s w i (os++ts) (a+b) := by
  apply front.seq
  rwa [step]

private theorem open_commit (s : Schedule p) (w i ht width) :
    OpeningBill s w i [.commit ht width] 0 := ⟨rfl,fun _ => rfl⟩

theorem levels_weight (s : Schedule p) (w : Weight) {ls first rate done i}
    (tail : s.levels.drop i = ls) (checked : check first (16+p-done) rate ls = true) :
    OpeningBill s w i (whirOps (16+p) done (config (⟨ls⟩ : Schedule p))) (classWeight w (levelPrices ls)) := by
  induction ls generalizing first rate done i with
  | nil => contradiction
  | cons lv ls ih =>
    obtain ⟨c,r,k,a,t,ws⟩ := lv
    have facts := checked
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at facts
    obtain ⟨_,hm,_,rpos,height,kpos,_⟩ := facts.1.1.1.1.1
    have dim : 16+p-(done+k)=c := by lia
    have code := code_at tail height rpos
    have cfg : (config s).drop i = ⟨k,r,t⟩ :: config (⟨ls⟩ : Schedule p) := by simp [config,←List.map_drop,tail]
    let count := chunks (c+r) t t
    have folds := open_folds s w i k
    cases ls with
    | nil =>
      have amount : levelCost s i 17 = queryPrice (2^(c+r)) a t 0 := by
        unfold levelCost
        dsimp only
        rw [code,cfg]
        rfl
      have inputs := folds.before (open_reads s w i (2^c+k))
      have qry := query_group s w i count false
      have paid := inputs.before qry
      have whole := paid.before (open_rounds s w (i+1) c)
      rw [amount] at whole
      simpa [config,whirOps,dim,levelPrices,classWeight,count,List.append_assoc,Nat.add_assoc]
        using whole
    | cons next rest =>
      obtain ⟨c',r',k',a',t',ws'⟩ := next
      have hi : ¬c≤5 := by intro h; simp [h] at facts
      have nextCheck := ite_eq_right hi ▸ facts.2
      have nextFacts := nextCheck
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at nextFacts
      have tail' : s.levels.drop (i+1) = (c',r',k',a',t',ws')::rest := by rw [←List.drop_drop,tail]; rfl
      have nextCode := code_at tail' nextFacts.1.1.1.1.1.2.2.2.2.1 nextFacts.1.1.1.1.1.2.2.2.1
      let ℓ := listAt (c',r',k',a',t',ws')
      have outOfDomain : levelCost s i 15 = pairs ℓ * c := by
        simp only [levelCost,code,nextCode,Nat.choose_two_right]
        rfl
      have amount : levelCost s i 17 = queryPrice (2^(c+r)) a t ℓ := by
        unfold levelCost
        dsimp only
        rw [code,cfg,nextCode]
        rfl
      have restBill := ih (first:=false) (rate:=r+k-(if first then 3 else 1)) (done:=done+k) tail' (dim ▸ nextCheck)
      let sh := (levelHeight c ⟨k',r',t'⟩, 2*2^k')
      have entry := (open_commit s w i sh.1 sh.2).before (open_reads s w i k)
      have nextOod := open_draws s w i (by decide : Whir.oodGrindingBits≠0) (show 0<c by lia)
      have middle := (entry.before nextOod).before (open_reads s w i 1)
      have cover := folds.before middle
      have paid := cover.before (query_group s w i count true)
      have whole := paid.before restBill
      rw [show Whir.oodGrindingBits=15 by decide,outOfDomain,amount] at whole
      rw [levelPrices]
      change OpeningBill s w i (whirOps (16+p) done (⟨k,r,t⟩ :: ⟨k',r',t'⟩ :: _))
          (classWeight w ([⟨1024,7,k⟩,⟨queryPrice (2^(c+r)) a t ℓ,17,1⟩] ++ [⟨pairs ℓ * c,15,1⟩] ++ _) )
      rw [whirOps,dim]
      simp only [classWeight]
      convert whole using 1
      · simp [sh,count,config,reads,List.append_assoc,show Whir.oodGrindingBits=15 by decide]
      · unfold classWeight; simp; lia

end MldsaGkr.Census
