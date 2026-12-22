import InnerProver.Rows.Accumulator
import InnerProver.Rows.Quartic

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.Verifier (powers polyEval sumcheck)
open LeanVM.Protocol.EndToEnd.Complete (follows_sumcheckRoundPoly)
open Bridge.Records Reduction RowConstraints TerminalDraw Proof.Protocol
open MldsaGkr.Verifier (PointClaim)

private def cubeSum : Nat → (List Bool → E) → E
  | 0, f => f []
  | k+1, f => cubeSum k fun bs => f (true :: bs) + f (false :: bs)

private theorem cubeSum_eq (k : Nat) (f : List Bool → E) :
    cubeSum k f = ∑ b : Bits k, f (List.ofFn b) := by
  induction k generalizing f with
  | zero => simp [cubeSum, Bits]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
    rw [cubeSum, ih, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.sum_add_distrib]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

def coefficients (τ ws : List E) (β : E) (cs : List PointClaim) (k : Nat)
    (xs : List E) (s : Grid) : List E :=
  quartic fun x => cubeSum k (pointValue τ ws β cs s xs x)

private theorem trial_sum {p : Nat} {g : Stack (2^p)} {xs : List E} {s : Grid}
    (h : Valid g xs s) {β : E} {cs : List PointClaim} (hc : Leaves g β cs)
    {τ : List E} (hτ : τ.length = dim p) (α : E) {k : Nat} (len : xs.length+(k+1) = dim p)
    (x : E) :
    cubeSum k (pointValue τ (powers α 457) β cs s xs x) =
      remaining (joint g β cs τ α) (xs++[x]) k := by
  rw [cubeSum_eq, remaining]
  apply Finset.sum_congr rfl
  intro b _
  have v : cubePoint (List.ofFn b) = List.ofFn (Sumcheck.vertex b) := by
    rw [cubePoint, List.map_ofFn]
    rfl
  rw [pointValue_eq h hc hτ α _ _ (by rwa [List.length_ofFn]), v, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The executable coefficient list evaluates as the mathematical quartic for
every trial value, including both endpoints. -/
theorem coefficients_eval {p : Nat} {g : Stack (2^p)} {xs : List E} {s : Grid}
    (h : Valid g xs s) {β : E} {cs : List PointClaim} (hc : Leaves g β cs)
    {τ : List E} (hτ : τ.length = dim p) (α : E) {k : Nat} (len : xs.length+(k+1) = dim p)
    (i : Fin (dim p)) (hi : xs.length = i.val) (x : E) :
    polyEval (coefficients τ (powers α 457) β cs k xs s) x =
      (honestRound (joint g β cs τ α) i (fun j => xs.getD j.val 0)).eval x := by
  apply quartic_eval
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro b _
    exact (line_degree ..).trans (row_poly_degree_le (rowPrior β cs) g _ α i)
  · intro y
    rw [trial_sum h hc hτ α len, remaining_round _ _ _ hi, show dim p - (i.val+1) = k by omega]

/-- The round message is the plain wire, in order c₀, c₂, c₃, c₄. -/
def rounds (τ ws : List E) (β : E) (cs : List PointClaim) :
    Nat → List E → Grid → Script (List E × Grid)
  | 0, _, s => .ret ([],s)
  | k+1, xs, s => do
    Script.sendList (wire none (coefficients τ ws β cs k xs s))
    let x ← Script.sampleE
    let (rs, last) ← rounds τ ws β cs k (xs++[x]) (advance s xs.length x)
    return (x::rs,last)

theorem rounds_follow {p : Nat} {g : Stack (2^p)} {β : E} {cs : List PointClaim}
    (hc : Leaves g β cs) {τ : List E} (hτ : τ.length = dim p) (α : E) (com : Commits)
    (k : Nat) (xs : List E) (s : Grid) (h : Valid g xs s) (len : xs.length+k = dim p) :
    Follows (fun com' a b => com' = com ∧ a.1 = b.1 ∧ b.1.length = k ∧
        Valid g (xs++b.1) a.2 ∧
        b.2 = MvPolynomial.eval (fun j => (xs++b.1).getD j.val 0) (joint g β cs τ α))
      (rounds τ (powers α 457) β cs k xs s)
      (sumcheck (remaining (joint g β cs τ α) xs k) 5 (List.replicate k none)) com := by
  induction k generalizing xs s with
  | zero =>
    apply Follows.ret_ret
    exact ⟨rfl, rfl, rfl, by simpa using h, by simp [remaining_zero]⟩
  | succ k ih =>
    let A := joint g β cs τ α
    let msg := coefficients τ (powers α 457) β cs k xs s
    let i : Fin (dim p) := ⟨xs.length, by omega⟩
    have value (x : E) : polyEval msg x = remaining A (xs++[x]) k := by
      rw [coefficients_eval h hc hτ α len i rfl, remaining_round _ _ _ rfl,
        show dim p - (i.val+1) = k by dsimp [i]; omega]
    have ends : polyEval msg 0 + polyEval msg 1 = remaining A xs (k+1) := by
      rw [value, value, remaining_succ]
    rw [rounds, List.replicate_succ, sumcheck]
    refine Follows.bind_of (follows_sumcheckRoundPoly 5 _ none msg
      (quartic_length _) (by decide) ends com) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
    rintro _ x _ ⟨rfl, rfl⟩
    rw [value]
    refine Follows.bind_of (ih _ _ (advance_valid h x) (by simp; omega)) ?_
    rintro _ ⟨rs,last⟩ ⟨ys,v⟩ ⟨rfl,eq,hl,ok,hv⟩
    dsimp only at eq hl ok hv
    subst ys
    apply Follows.ret_ret
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ok hv
    exact ⟨rfl, rfl, by simp [hl], ok, hv⟩

end MldsaGkr.Prover.Rows
