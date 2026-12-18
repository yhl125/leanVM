import MldsaGkr.Soundness.Program
import MldsaGkr.Soundness.Ledger
import MldsaGkr.Proof.Rom.PrefixCost

namespace MldsaGkr
open LeanVM (log2Ceil)
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec VerifierProgram

variable {p : Nat}

def prefixOps (p : Nat) := reads 4 ++ [.commit (p+11) 64] ++ reduceOps p

def QV (s : Schedule p) : Nat :=
  let pre :=  prefixOps p
  let cfg := config s
  let full := pre ++ [.draw] ++ whirOps (16+p) 0 cfg
  let form := 2*2^p + MldsaGkr.Proof.Rom.pathHashes (16+p) cfg + 1 + MldsaGkr.Proof.Rom.duplexCost full 0 false
  let proof := 1 + MldsaGkr.Proof.Rom.duplexCost pre 0 false + (4 + whirCost (p+11) (16+p) cfg + 4)/4
  max form proof

theorem front_fits (n : Nat) (s : Schedule (depth n)) (hs : Checked (depth n) s) (d : MldsaGkr.Verifier.Digest) :
    Fits (fun _ => True) (prefixOps (depth n)) (front n s d) := by
  have hshape : Fits (fun _ => True) (reads 4) (shapeFrag n (depth n)) := by
    unfold shapeFrag
    exact (Fits.reads _).lastSeq fun _ _ => (Fits.check _).weakening fun _ _ => trivial
  obtain ⟨lv,rest,hc,hk,hr⟩ := root_geometry hs
  have hroot : Fits (fun _ => True) [.commit (depth n+11) 64] (root s) := by
    rw [root,hc]
    simp only [levelHeight,hk,hr]
    rw [show 16+depth n-6+1 = depth n+11 by lia]
    exact commitFit _ _
  unfold prefixOps front
  rw [List.append_assoc]
  exact (Fits.check _).seq fun _ _ => hshape.seq fun _ _ =>
    hroot.seq fun _ _ => reductionsFit n (depth n) (depth_ge n) d

private theorem height_checked {ls first mu rate} (hc : check first mu rate ls = true) (H : Nat)
    (height : ∀ lv ∈ ls.head?, lv.1 + lv.2.1 ≤ H) :
    whirHeightsLE H mu (config (⟨ls⟩ : Schedule p)) = true ∧
      queryDepthsLE mu (config (⟨ls⟩ : Schedule p)) = true := by
  induction ls generalizing first mu rate with
  | nil => contradiction
  | cons lv rest ih =>
    obtain ⟨c,r,k,a,t,e,ws⟩ := lv
    have facts := ((Bool.and_eq_true _ _).mp hc).1
    simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at facts
    obtain ⟨hk,hm,hr,hrpos,h64,_⟩ := facts.1.1
    have hhere : c+r ≤ H := height _ rfl
    have dim : mu-k = c := by lia
    cases rest with
    | nil =>
      exact ⟨rfl, by simpa only [config,List.map_cons,List.map_nil,levelConfig,queryDepthsLE,
        Bool.and_true,decide_eq_true_eq,dim] using And.intro (show 1 ≤ c+r by lia) h64⟩
    | cons next tail =>
      obtain ⟨cc,rr,kk,aa,tt,ee,ww⟩ := next
      have hnext : check false c (r+3) ((cc,rr,kk,aa,tt,ee,ww)::tail) = true := check_tail hc
      have recFacts := ((Bool.and_eq_true _ _).mp hnext).1
      simp only [geometry,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,ite_false] at recFacts
      obtain ⟨kkEq,ccEq,rrEq,_⟩ := recFacts.1.1
      have hbound : cc+rr ≤ H := by clear * - hhere kkEq ccEq rrEq; omega
      have recurse :=  ih hnext (by intro x hx; obtain rfl := Option.mem_some_iff.mp hx; exact hbound)
      exact ⟨by
        change ((decide (mu-k-kk+rr ≤ H) && decide (3*2^kk ≤ 64)) && whirHeightsLE H (mu-k) (config (⟨(cc,rr,kk,aa,tt,ee,ww)::tail⟩ : Schedule p))) = true
        simp only [Bool.and_eq_true, decide_eq_true_eq,dim]
        exact ⟨⟨by lia, by rw [kkEq]; rfl⟩,recurse.1⟩, by
        change (decide (1 ≤ mu-k+r ∧ mu-k+r ≤ 64) && queryDepthsLE (mu-k) (config (⟨(cc,rr,kk,aa,tt,ee,ww)::tail⟩ : Schedule p))) = true
        rw [Bool.and_eq_true,decide_eq_true_eq,dim]
        exact ⟨⟨by lia,h64⟩,recurse.2⟩⟩

theorem reductions_all (p : Nat) (hp : p ≤ 53) (f : Op → Bool) (read : f .read = true)
    (draw : f .draw = true) (grind : ∀ k ≤ 64, f (.work k) = true) :
    (reduceOps p).all f = true := by
  have work (k) (hk : k ≤ 64) : (Fits.workOps k).all f = true := by
    unfold Fits.workOps; split <;> simp [grind k hk]
  have adaptive (v : Nat) (_hv : v ≤ 2^67) := work (grindingBits v) (Nat.zero_le _)
  have static := work (grindingBits (productBits-1)) (by decide)
  have hpw : 2^p ≤ 2^53 := Nat.pow_le_pow_right (by decide) hp
  have rd (k) : (reads k).all f = true := by simp [reads,read]
  have dr (k) : (draws k).all f = true := by simp [draws,draw]
  have rnd (w n) : (rounds w n).all f = true := by
    simp [rounds,rd,draw]
  have pr (k j) : (productOps k j).all f = true := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => simp [productOps,ih,rd,rnd,draw]
  have fixed (n g) : (fixedOps n g).all f = true := by
    simp [fixedOps,rd,rnd,static,draw]
  have gd {α} (fam) (ls : List (List α)) (ex) (hbits : p+10+ex+log2Ceil (ls.getLast?.getD []).length ≤ 2^67) :
      (gadgetOps p fam ls ex).all f = true := by
    simp only [gadgetOps,List.all_append,adaptive _ hbits,dr,Bool.true_and,Bool.and_true,List.all_flatMap,
      List.all_cons,List.all_nil,read]
    split_ifs <;> simp [List.all_eq_true,rd]
    all_goals
      intro a b _ x hx
      split at hx
      · exact List.all_eq_true.mp (rnd _ _) _ hx
      · exact List.all_eq_true.mp (fixed _ _) _ hx
  have kl (n) : (keccakLayerOps n).all f = true := by
    simp [keccakLayerOps,rd,rnd,draw]
  simp [reduceOps,oodOps,ringOps,productPlan,rowOps,keccakOps,familyOps,linearOps,
    rd,dr,
    adaptive _ (show 2^p*5720 ≤ 2^67 by lia),adaptive _ (show 14+p+451+5 ≤ 2^67 by lia),
    adaptive _ (show p+7 ≤ 2^67 by lia),adaptive _ (show 20+p+684 ≤ 2^67 by lia),rnd,pr,kl,draw,read]
  have bf : log2Ceil (Data.butterfly.getLast?.getD []).length = 7 := by decide
  have pw : log2Ceil (Data.pointwise.getLast?.getD []).length = 6 := by decide
  exact ⟨List.all_eq_true.mp (gd _ _ _ (by rw [bf]; lia)), List.all_eq_true.mp (gd _ _ _ (by rw [bf]; lia)),
    List.all_eq_true.mp (gd _ _ _ (by rw [bf]; lia)), List.all_eq_true.mp (gd _ _ _ (by rw [pw]; lia))⟩

private theorem prefix_ok (p : Nat) (hp : p ≤ 53) : (prefixOps p).all (MldsaGkr.Proof.Rom.frontOp (p+11)) = true := by
  have ok := reductions_all p hp (MldsaGkr.Proof.Rom.frontOp (p+11)) rfl rfl (fun _ _ => rfl)
  simp only [prefixOps,List.all_append,ok,Bool.and_true]
  simp [reads,MldsaGkr.Proof.Rom.frontOp]


theorem opening_unit (s : Schedule p) (cs : List StackClaim) :
    (openingG s cs).bind (fun _ => ret ()) = plainOpening s cs := by
  unfold openingG plainOpening
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
  congr 1; funext x; congr 1; funext y
  exact Whir.Sound.whirLevelsG_unit _ _ _ _ _ _

theorem program_plain (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) :
    program n s d = (front n s d).bind (fun cs => (plainOpening s cs).bind fun _ => ret true) := by
  unfold program programG
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
  congr 1; funext cs
  rw [←opening_unit]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

private theorem plain_cost {s : Schedule p} (hs : Checked p s) (cs) :
    Costs (p+11) (plainOpening s cs) (4+whirCost (p+11) (16+p) (config s)) (fun _ => True) := by
  have bounds := height_checked (p := p) hs (p+11) (by
    obtain ⟨ls⟩ := s
    cases ls with
    | nil => contradiction
    | cons lv rest =>
      obtain ⟨c,r,k,a,t,e,ws⟩ := lv
      have geom := ((Bool.and_eq_true _ _).mp hs).1
      simp only [geometry,Bool.and_eq_true,decide_eq_true_eq,ite_true] at geom
      obtain ⟨hk,hm,hr,_⟩ := geom.1.1
      intro x hx; obtain rfl := Option.mem_some_iff.mp hx
      dsimp only; lia)
  unfold plainOpening
  apply Costs.seq (Costs.require (n := 0) _) _ (by lia)
  intro u _
  apply Costs.seq Costs.sampleE _ (by lia)
  intro y _
  rw [Nat.sub_zero,Nat.add_sub_cancel_left]
  exact costs_whirLevels (height := p+11) (16+p) _ _ (config s) 0 ⟨_,[],[]⟩ (16+p) rfl bounds.1 bounds.2

noncomputable def familyVerifier (n : Nat) (s : Schedule (depth n)) (z : MldsaGkr.Verifier.Digest × Proof) :=
  verifierComp (MldsaGkr.Proof.Rom.innerSeed z.1) (program n s z.1) z.2

theorem queryBound (n : Nat) (s : Schedule (depth n)) (hs : Checked (depth n) s)
    (z : MldsaGkr.Verifier.Digest × Proof) : IsTotalQueryBound (familyVerifier n s z) (QV s) := by
  apply IsTotalQueryBound.mono _ (Nat.le_max_right _ _)
  unfold familyVerifier verifierComp LeanVM.Protocol.Compile.Rom.verify
  rw [Nat.add_assoc]
  refine isTotalQueryBound_bind (isTotalQueryBound_seedRun (MldsaGkr.Proof.Rom.innerSeed z.1)) fun st => ?_
  unfold runProofWithHash
  rw [program_plain, ←Nat.add_zero (MldsaGkr.Proof.Rom.duplexCost _ _ _ + _)]
  refine isTotalQueryBound_bind (MldsaGkr.Proof.Rom.prefix_bound (front_fits n s hs z.1) _ _ _
    (prefix_ok _ (checked_depth_le hs)) _ (by simp) (by simp) ?_) fun o => ?_
  · intro cs _ s' hk hh
    have h := (plain_cost hs cs).bind (m := 0) (f := fun _ => ret true)
      (R := fun _ => True) (fun _ _ => trivial)
    exact (isTotalQueryBound_run _ _ s' _ _ h hh hk).mono (by lia)
  · split <;> trivial

end MldsaGkr
