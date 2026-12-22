import InnerProver.Linear.Script

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.Verifier (sumcheck polyEval)
open LeanVM.Protocol.EndToEnd.Complete (follows_sumcheckRoundPoly)
open Finset

def Sized (n : Nat) (ts : List Pair) : Prop :=
  ∀ t ∈ ts, t.1.size = 2^n ∧ t.2.size = 2^n

noncomputable def inner (t : Pair) : E :=
  ∑ i ∈ range t.1.size, t.1.getD i 0 * t.2.getD i 0

noncomputable def claim (ts : List Pair) : E := (ts.map inner).sum

def atPoint (ts : List Pair) (r : List E) : E :=
  (ts.map fun t => mleA t.1 r * mleA t.2 r).sum

private theorem sizes (n : Nat) (ts : List Pair) (h : Sized (n+1) ts) (x : E) :
    Sized n (ts.map fun t => prodFold t x) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simp [prodFold,foldPairsA,(h b hb).1,(h b hb).2,pow_succ]

private theorem pair_value (t : Pair) (ht : t.1.size = t.2.size) (x : E) :
    polyEval (prodRound t) x = inner (prodFold t x) := by
  rw [polyEval_prodRound,inner,prodFold]
  simp only [show (foldPairsA x t.1).size = t.1.size/2 by simp [foldPairsA]]
  apply sum_congr rfl
  intro i hi
  have ha := mem_range.mp hi
  rw [getD_foldPairsA _ _ ha,getD_foldPairsA x t.2 (ht ▸ ha)]
  ring

private theorem pair_ends (n : Nat) (t : Pair) (h : t.1.size = 2^(n+1)) :
    polyEval (prodRound t) 0 + polyEval (prodRound t) 1 = inner t := by
  rw [polyEval_prodRound,polyEval_prodRound,inner,h,LeanVM.Protocol.KeccakGkr.sum_cube_succ,
    show 2^(n+1)/2 = 2^n by rw [pow_succ,Nat.mul_div_cancel _ (by decide)],← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [← add_assoc,CharTwo.add_self_eq_zero]

private theorem message_ok (n : Nat) (ts : List Pair) (h : Sized (n+1) ts) :
    (message ts).length = 3 ∧
    polyEval (message ts) 0 + polyEval (message ts) 1 = claim ts ∧
    ∀ x, polyEval (message ts) x = claim (ts.map fun t => prodFold t x) := by
  induction ts with
  | nil => simp [message,claim,polyEval]
  | cons t ts ih =>
    obtain ⟨l,e,v⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    obtain ⟨a,b⟩ := h t List.mem_cons_self
    rw [show message (t::ts) = addCoeffs (prodRound t) (message ts) from rfl]
    simp only [length_addCoeffs,l,length_prodRound,max_self,polyEval_addCoeffs]
    refine ⟨trivial,?_,fun x => ?_⟩
    · rw [add_add_add_comm,pair_ends n t a,e]
      rfl
    · rw [pair_value _ (a.trans b.symm),v]
      rfl

theorem rounds_follow (cs : Commits) (n : Nat) (ts : List Pair) (h : Sized n ts) :
    Follows (fun cs' r v => cs' = cs ∧ r = v.1 ∧ v.1.length = n ∧ v.2 = atPoint ts v.1)
      (rounds n ts) (sumcheck (claim ts) 3 (List.replicate n none)) cs := by
  induction n generalizing ts with
  | zero =>
    apply Follows.ret_ret
    refine ⟨rfl,rfl,rfl,?_⟩
    unfold claim atPoint
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [inner,(h t ht).1,pow_zero,sum_range_one]
    rfl
  | succ n ih =>
    obtain ⟨l,e,v⟩ := message_ok n ts h
    rw [rounds,List.replicate_succ,sumcheck]
    refine Follows.bind_of (follows_sumcheckRoundPoly 3 _ none (message ts) l (by decide) e cs) ?_
    rintro _ _ _ ⟨rfl,rfl⟩
    refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
    rintro _ x _ ⟨rfl,rfl⟩
    rw [v]
    refine Follows.bind_of (ih _ (sizes n ts h x)) ?_
    rintro _ _ ⟨r,c⟩ ⟨rfl,rfl,len,hc⟩
    apply Follows.ret_ret
    refine ⟨rfl,rfl,congrArg Nat.succ len,?_⟩
    simp only [atPoint,List.map_map] at hc
    exact hc

end MldsaGkr.Prover.Linear
