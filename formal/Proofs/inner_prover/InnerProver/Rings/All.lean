import InnerProver.Root.Front
import InnerProver.Opening.All
import LeanVM.Protocol.EndToEnd.Complete.Ring
import LeanVM.Protocol.EndToEnd.Front.RingMultilinear
import LeanVM.Protocol.RingVerifier
import MldsaGkr.Proof.Opening.Claims

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete LeanVM.Protocol.KeccakGkr
open LeanVM.Prover LeanVM.Prover.Enc

-- As in MldsaGkr.Proof.Opening.Rings.lowLayout, only the qkeccak slot is read.
private def lowLayout (μ v : Nat) : Layout :=
  ⟨0, 0, [], [], [], [], List.replicate (qkeccak+1) (some ⟨v, 0⟩), μ, rootRowWords 6, []⟩

/-- Sample A then B. Scatter B into the first eighth and A into the full stack. -/
def ringsScript (p : Nat) (ra sa rb sb : List E) (z : Verifier.PointClaim) :
    Script (List ClaimDesc) := do
  let a ← ringFast ra sa
  let b ← ringFast rb sb
  return [b.claim (lowLayout (16+p) (p+13)), a.claim (lowLayout (16+p) (16+p)), .ood z.1 z.2]

def ringsProgram (p : Nat) (ra sa rb sb : List E) (o : StackClaim) :
    VerifierProgram (List StackClaim) := do
  let a ← Verifier.ringAFrag ra sa
  let b ← Verifier.ringBFrag rb sb
  return Verifier.stackClaims p a b o

/-- Conditions selecting the scatter branches of Spec.Prover.Whir.addClaim. -/
def Rings.scatterFits (μ : Nat) (d : ClaimDesc) : Prop :=
  match d with
  | .ring l _ pt f g =>
    let v := (l.placement qkeccak).variableCount
    pt.length = v ∧ v ≤ μ ∧ f.length = ringMapWidth ∧ g.length = ringMapWidth
  | .ood z _ => z.length = μ
  | .column .. => False

attribute [local irreducible] Follows in
private theorem switch_complete {μ h v : Nat} (q : Column μ) (hv : v = h+6) (fit : v ≤ μ)
    (pt sv : List E) (hs : slicesTrue h (Front.qkAt 0 q) pt sv)
    (weight : Verifier.RingResult → List E → E)
    (hw : ∀ r x, x.length = μ →
      (⟨v, 0⟩ : Placement).eqAbove x * r.2 (x.take v) = weight r x) (cs : Commits) :
    Follows (fun cs' a r =>
      let d := a.claim (lowLayout μ v)
      cs' = cs ∧ Rings.scatterFits μ d ∧ d.denote.2 = r.1 ∧
      (∀ x, x.length = μ → d.denote.1 x = weight r x) ∧
      StackClaim.Holds μ (weight r, r.1) q ∧ IsMultilinearFn μ (weight r))
      (ringFast pt sv) (ringSwitch pt sv) cs := by
  subst v
  simp only [ringFast, ringSwitch, Script.bind_eq, Script.pure_eq, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, show ringMapWidth = 8 from rfl]
  refine Follows.bind_of (Follows.sampleN_sampleN cs 16) ?_
  rintro _ ch _ ⟨rfl, rfl, hch⟩
  let f := ch.take 8
  let g := ch.drop 8
  let r : Verifier.RingResult := (ringTarget sv f g, fun x => ringWeight pt x (ringCoefficients f g))
  have holds := Complete.ringClaim_holds_of_slicesTrue (layout := lowLayout μ (h+6))
    (off := 0) rfl (dvd_zero _) (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) fit)
    q hs hch
  rw [← Ring.verifier_ringTarget, ← Ring.verifier_ringCoefficients] at holds
  refine Follows.ret_ret ⟨rfl, ?_, rfl, hw r, ?_, ?_⟩
  · change pt.length = h+6 ∧ h+6 ≤ μ ∧ f.length = 8 ∧ g.length = 8
    exact ⟨hs.1, fit, by simp [f, hch], by simp [g, hch]⟩
  · unfold StackClaim.Holds at holds ⊢
    exact Eq.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (· * ofK (q.values.getD i 0)) (hw r _ (length_boolPoint μ i)).symm) holds
  · exact isMultilinearFn_congr (Front.isMultilinearFn_ringWeight μ ⟨h+6, 0⟩ pt
      (ringCoefficients f g)) (hw r)

/-- The list passed to WHIR and its executable descriptions agree in stack coordinates. -/
def Rings.Ready (p : Nat) (q : Column (16+p)) (ds : List ClaimDesc) (cs : List StackClaim) : Prop :=
  cs.length = 3 ∧ cs.length ≤ maxStackedClaims ∧
  (∀ c ∈ cs, StackClaim.Holds (16+p) c q) ∧
  (∀ c ∈ cs, IsMultilinearFn (16+p) c.1) ∧
  (∀ d ∈ ds, Rings.scatterFits (16+p) d) ∧
  ds.map (fun d => d.denote.2) = cs.map (·.2) ∧
  ∀ x : List E, x.length = 16+p →
    ds.map (fun d => d.denote.1 x) = cs.map (fun c => c.1 x)

attribute [local irreducible] Follows in
theorem rings_complete (p : Nat) (q : Column (16+p)) (ra sa rb sb : List E)
    (ha : slicesTrue (p+10) (fun i => q.values.getD i 0) ra sa)
    (hb : slicesTrue (p+7) (fun i => q.values.getD i 0) rb sb)
    (z : Verifier.PointClaim) (o : StackClaim) (ho : OodTrue q z o) (cs : Commits) :
    Follows (fun cs' ds claims => cs' = cs ∧ Rings.Ready p q ds claims)
      (ringsScript p ra sa rb sb z) (ringsProgram p ra sa rb sb o) cs := by
  have atZero : Front.qkAt 0 q = fun i => q.values.getD i 0 := by
    funext i
    simp [Front.qkAt, Vector.getD]
  rw [← atZero] at ha hb
  simp only [ringsScript, ringsProgram, Script.bind_eq, VerifierProgram.bind_eq]
  refine Follows.bind_of (switch_complete q (v := 16+p) (by omega) le_rfl ra sa ha
    (fun a => a.2) (fun r _ hx => Proof.Opening.full_weight r.2 hx) cs) ?_
  rintro cs₁ a ra' ⟨rfl, fa, va, wa, ta, ma⟩
  refine Follows.bind_of (switch_complete q (v := p+13) rfl (by omega) rb sb hb
    (fun b => (Verifier.claimB p b).1) (fun r x _ => (Proof.Opening.low_weight _ r.2 x).symm) cs₁) ?_
  rintro _ b rb' ⟨rfl, fb, vb, wb, tb, mb⟩
  obtain ⟨hz, _, rfl, tood, mood⟩ := ho
  refine Follows.ret_ret ⟨rfl, rfl, show 3 ≤ maxStackedClaims by decide, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Verifier.stackClaims, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨tb, ta, tood⟩
  · simp only [Verifier.stackClaims, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨mb, ma, mood⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fb, fa, hz⟩
  · simp only [List.map_cons, List.map_nil, Verifier.stackClaims, vb, va]
    rfl
  · intro x hx
    simp only [List.map_cons, List.map_nil, Verifier.stackClaims, wb x hx, wa x hx]
    rfl

/-- The WHIR arrays pair to the three weighted targets, and the weight array
interpolates the verifier's basis after rotating the six lane bits. -/
theorem rings_stacked (p : Nat) (q : Column (16+p)) (ds : List ClaimDesc) (cs : List StackClaim)
    (h : Rings.Ready p q ds cs) (lam : E) :
    let s := [1, lam, lam^2]
    let w := (basisTableA (16+p) s ds).toList
    powers lam ds.length = s ∧ powers lam cs.length = s ∧
    dot s (cs.map (·.2)) = dot w (stackTableA (16+p) q.values.toArray).toList ∧
    IsMultilinearFn (16+p) (batchedBasis s cs) ∧
    ∀ x : List E, x.length = 16+p →
      multilinearEval w x = batchedBasis s cs (x.drop 6 ++ x.take 6) := by
  obtain ⟨hc, _, holds, ml, _, values, weights⟩ := h
  have hd : ds.length = cs.length := by simpa only [List.length_map] using congrArg List.length values
  have hp : powers lam cs.length = [1, lam, lam^2] := by
    simp [hc, powers, powersFrom, pow_two]
  have hμ : laneBits ≤ 16+p := Nat.le_trans (by decide) (Nat.le_add_right 16 p)
  have table (s : List E) : (basisTableA (16+p) s ds).toList = basisTable (16+p) s cs := by
    rw [toList_basisTableA]
    unfold basisTable tableOf
    refine List.map_congr_left fun i _ => ?_
    simp only [batchedBasis, List.map_map, Function.comp_def]
    rw [weights _ (by simp only [List.length_append, List.length_take, List.length_drop,
      length_boolPoint]; omega)]
  dsimp only
  rw [hd, table, toList_stackTableA q]
  exact ⟨hp, hp, dot_values_eq_dot hμ q _ cs holds, isMultilinearFn_batchedBasis _ cs ml,
    multilinearEval_basisTable hμ _ cs ml⟩

attribute [local irreducible] Follows in
/-- The suffix of program_split, using the commitment and out-of-domain pair from root_complete. -/
theorem rings_opening_complete (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) (q : Column (16+p))
    (hroot : RowShaped 64 43 (stackWord (16+p) 1 q)) (ra sa rb sb : List E)
    (ha : slicesTrue (p+10) (fun i => q.values.getD i 0) ra sa)
    (hb : slicesTrue (p+7) (fun i => q.values.getD i 0) rb sb)
    (z : Verifier.PointClaim) (o : StackClaim) (ho : OodTrue q z o) :
    Follows (fun _ _ verdict => verdict = true)
      ((ringsScript p ra sa rb sb z).bind (openingScatter p q.values.toArray))
      (do
        let a ← Verifier.ringAFrag ra sa
        let b ← Verifier.ringBFrag rb sb
        plainOpening (generated p) (Verifier.stackClaims p a b o)
        return true)
      [stackCommit (16+p) 1 q] := by
  let tail := fun claims => (plainOpening (generated p) claims).bind fun _ =>
    VerifierProgram.ret true
  suffices Follows (fun _ _ verdict => verdict = true)
      ((ringsScript p ra sa rb sb z).bind (openingScatter p q.values.toArray))
      ((ringsProgram p ra sa rb sb o).bind tail) [stackCommit (16+p) 1 q] by
    simpa only [ringsProgram, tail, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
      VerifierProgram.pure_eq, VerifierProgram.ret_bind] using this
  refine Follows.bind_of (rings_complete p q ra sa rb sb ha hb z o ho _) ?_
  rintro _ ds claims ⟨rfl, _, len, holds, ml, _, _, weights⟩
  rw [openingScatter_eq_on p q ds claims weights, ← Script.bind_ret (openingScript _ _ _)]
  exact Follows.bind_of (opening_complete p lo hi q hroot claims len holds ml)
    fun _ _ _ _ => Follows.ret_ret rfl

end MldsaGkr.Prover
