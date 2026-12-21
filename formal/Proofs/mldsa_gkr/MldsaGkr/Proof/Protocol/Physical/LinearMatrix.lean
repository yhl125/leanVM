import MldsaGkr.Proof.Protocol.Physical.NativeSums

namespace MldsaGkr.Proof.Protocol.Physical.Linear
open Profiles (Variant layout)
open MldsaGkr.Reduction
open Reduction.LinearConsistency (drawDim locationDim coordinates weighted weighted_at)
open Bridge.Sets (Stack position)
open LeanVM.Parameters
open Verifier.Sets (flatIds)
open Finset MvPolynomial
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

set_option genSizeOf false in
set_option genInjectivity false in
set_option genCtorIdx false in
inductive ThetaTerm (V : Variant) where
  | wiring (s : Fin 19) | outLane (l : Fin 25) | middle | opening (o : Fin (layout V).openings)
  | stage (fam : Fin 3) (h : Fin 8) | pwClaim

def batchDegree (V : Variant) := 45+(layout V).openings+24
abbrev termCount (V : Variant) := batchDegree V + 1

theorem degree_eq (V : Variant) : batchDegree V = (layout V).linearItems-1 := by cases V <;> rfl
theorem count_eq (V : Variant) : termCount V = (layout V).linearItems := by cases V <;> rfl

variable {V : Variant}

def ThetaTerm.exponent : ThetaTerm V → Fin (termCount V)
  | .wiring s => ⟨s.val, by unfold termCount batchDegree; omega⟩
  | .outLane l => ⟨19+l.val, by unfold termCount batchDegree; omega⟩
  | .middle => ⟨44, by unfold termCount batchDegree; omega⟩
  | .opening o => ⟨45+o.val, by unfold termCount batchDegree; omega⟩
  | .stage f h => ⟨45+(layout V).openings+8*f.val+h.val, by unfold termCount batchDegree; omega⟩
  | .pwClaim => ⟨batchDegree V, Nat.lt_succ_self _⟩

def termAt (j : Fin (termCount V)) : ThetaTerm V :=
  if a : j.val < 19 then .wiring ⟨_,a⟩ else
  if b : j.val < 44 then .outLane ⟨j.val-19, by omega⟩ else
  if _mid : j.val = 44 then .middle else
  if c : j.val < 45+(layout V).openings then .opening ⟨j.val-45, by omega⟩ else
  if d : j.val < batchDegree V then .stage ⟨(j.val-(45+(layout V).openings))/8,
    by unfold batchDegree at d; omega⟩ ⟨(j.val-(45+(layout V).openings))%8,by omega⟩
  else .pwClaim

theorem termAt_exponent (t : ThetaTerm V) : termAt t.exponent = t := by
  cases t <;> dsimp only [ThetaTerm.exponent] <;> unfold termAt batchDegree <;> repeat' split
  all_goals first | rfl | (exfalso; dsimp at *; omega) | (congr 1 <;> apply Fin.ext <;> dsimp <;> omega)

theorem exponent_termAt (j : Fin (termCount V)) : (termAt j).exponent = j := by
  have hj := j.isLt
  unfold termCount batchDegree at hj
  unfold termAt batchDegree
  split_ifs <;> apply Fin.ext <;> simp only [ThetaTerm.exponent,batchDegree] <;> omega

set_option genSizeOf false in
set_option genInjectivity false in
structure Claims (V : Variant) (p : Nat) where
  head : Fin (2^p) → Fin 2048 → SparseRow E p
  digest : Fin 4 → SparseRow E p
  scalar : ThetaTerm V → SparseRow E p

variable {p : Nat}
open Reduction.Sumcheck

def familyRow (V : Variant) (k : Nat) (i : Fin (2^p)) (j : Fin (2^LocalWiring.dim V k)) : SparseRow E p :=
  LocalWiring.row V i k j

def gather {A : Type} (rows : Claims V p) (scalar : SparseRow E p → A)
    (fold : ∀ {d}, d ≤ locationDim → (Fin (2^p) → Fin (2^d) → SparseRow E p) → A) :
    ThetaTerm V → A
  | .wiring s =>
    if h : s.val ∈ flatIds then fold (dim_le V h) (familyRow V s.val)
    else if s.val = 17 then fold (d:=11) (by decide) rows.head
    else if s.val = 18 then fold (d:=2) (by decide) (fun i j => if i.val = 0 then rows.digest j else 0)
    else scalar 0
  | t => scalar (rows.scalar t)

def termRow (rows : Claims V p) (x : Fin (drawDim p) → E) : ThetaTerm V → SparseRow E p :=
  gather rows id (fun hd => foldRows hd x)

def discrepancy (g : Stack (2^p)) (rows : Claims V p) : ThetaTerm V → MvPolynomial (Fin (drawDim p)) E :=
  gather rows (fun r => C (rowValue g r)) (fun hd f => weighted hd (fun i j => rowValue g (f i j)))

def FalseTerm (g : Stack (2^p)) (rows : Claims V p) (t : ThetaTerm V) :=
  discrepancy g rows t ≠ 0

def combined (rows : Claims V p) (x : Fin (drawDim p) → E) (θ : E) : SparseRow E p :=
  ∑ j : Fin (termCount V), θ^j.val • termRow rows x (termAt j)

theorem at_vertex {d : Nat} {hd : d ≤ locationDim} {a : Fin (2^p) → Fin (2^d) → E}
    (zero : weighted hd a = 0) (i j) : a i j = 0 := by
  rw [←weighted_at hd a i j,zero,map_zero]

private theorem weighted_degree {d : Nat} (hd : d ≤ locationDim)
    (a : Fin (2^p) → Fin (2^d) → E) : (weighted hd a).totalDegree ≤ drawDim p :=
  (degree_interpolate ..).trans (Nat.add_le_add_right hd p)

private theorem discrepancy_degree (g : Stack (2^p)) (rows : Claims V p) (t : ThetaTerm V) :
    (discrepancy g rows t).totalDegree ≤ drawDim p := by
  cases t <;> simp only [discrepancy,gather,totalDegree_C,Nat.zero_le]
  split_ifs <;> first | exact weighted_degree .. | simp

private theorem fold_value {d : Nat} (g : Stack (2^p)) (hd : d ≤ locationDim)
    (x : Fin (drawDim p) → E) (rows : Fin (2^p) → Fin (2^d) → SparseRow E p) :
    rowValue g (foldRows hd x rows) =
      eval x (weighted hd (fun i j => rowValue g (rows i j))) := by
  simp [foldRows,weighted,eval_interpolate,mul_comm]

theorem term_value (g : Stack (2^p)) (rows : Claims V p)
    (x : Fin (drawDim p) → E) (t : ThetaTerm V) :
    rowValue g (termRow rows x t) = eval x (discrepancy g rows t) := by
  cases t <;> simp only [termRow,discrepancy,gather,id_eq,eval_C]
  split_ifs <;> first | exact fold_value .. | simp

def batchError (g : Stack (2^p)) (rows : Claims V p) (x : Fin (drawDim p) → E) (θ : E) :=
  (Sumcheck.powers (m := batchDegree V) (fun j => eval x (discrepancy g rows (termAt j)))).eval θ

theorem batchError_eq (g : Stack (2^p)) (rows : Claims V p)
    (x : Fin (drawDim p) → E) (θ : E) :
    batchError g rows x θ =
      (combined rows x θ) none -
      ∑ b, eval (vertex b) (productPoly g (fun k => combined rows x θ (some k))) := by
  simp_rw [product_at]
  change _ = (combined rows x θ) none - lhs g (combined rows x θ)
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  change _ = rowValue g (combined rows x θ)
  simp [combined,term_value,batchError,powers_eval,mul_comm]

open scoped Classical in
theorem linearConsistency_joint_bad_le (g : Stack (2^p)) (rows : Claims V p)
    (bad : ∃ t, FalseTerm g rows t) :
    (univ.filter (fun z : (Fin (drawDim p) → E) × E =>
      (combined rows z.1 z.2) none =
      ∑ b, eval (vertex b) (productPoly g (fun k => combined rows z.1 z.2 (some k))))).card ≤
      (drawDim p + batchDegree V) * Fintype.card E ^ drawDim p := by
  obtain ⟨t,ht⟩ := bad
  have e := joint_coeff_bad_le (m:=batchDegree V) (fun j => discrepancy g rows (termAt j))
    ⟨t.exponent,by rwa [termAt_exponent],discrepancy_degree ..⟩
  simpa only [batchError_eq,sub_eq_zero] using
    (show (univ.filter (fun z : (Fin (drawDim p) → E) × E => batchError g rows z.1 z.2 = 0)).card ≤ _ from e)

end
end MldsaGkr.Proof.Protocol.Physical.Linear
