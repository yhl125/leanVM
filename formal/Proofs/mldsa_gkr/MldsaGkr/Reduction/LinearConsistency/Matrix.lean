import MldsaGkr.Reduction.LinearConsistency.Joint
import MldsaGkr.Reduction.LinearConsistency.Rounds

namespace MldsaGkr.Reduction.LinearConsistency
open MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Bridge.MatrixRows (localWord plane)
open MldsaGkr.Reduction.TerminalDraw (Bits address weight)
open MldsaGkr.Reduction.Sumcheck
open MldsaGkr.Reduction.FixedProjection (bitE)
open Finset MvPolynomial
noncomputable section
open scoped Classical

/-- The constant coordinate is the public RHS, the other coordinates address
bit planes of the interleaved stack. Addition and scaling act on both. -/
abbrev SparseRow (E : Type*) (p : ℕ) := Option (Bits (roundCount p)) → E

variable {E : Type*} [Field E] {p : ℕ}

def lhs (g : Stack (2^p)) (q : SparseRow E p) :=
  ∑ b, q (some b) * bitTable g b

def rowValue (g : Stack (2^p)) : SparseRow E p →ₗ[E] E where
  toFun q := q none + lhs g q
  map_add' a b := by simp [lhs, add_mul, sum_add_distrib]; ring
  map_smul' w a := by simp [lhs, mul_add, mul_sum, mul_assoc]

private def cubeAddress (i : Fin (2^p)) (offset : ℕ) (h : offset/64 < 65536) :
    Bits (roundCount p) :=
  let idx : Fin (2^p * 65536) := ⟨i.val+2^p*(offset/64), calc
    _ < 2^p*(offset/64+1) := by rw [Nat.mul_succ]; lia
    _ ≤ _ := Nat.mul_le_mul_left _ h⟩
  Fin.append ((address 6).symm ⟨offset%64, Nat.mod_lt _ (by decide)⟩)
    ((address (wordDim p)).symm (idx.cast (by simp [wordDim, pow_add, Nat.mul_comm])))

def cellRow (i : Fin (2^p)) (a : ℕ) : SparseRow E p :=
  if h : a/64 < 65536 then Pi.single (some (cubeAddress i a h)) 1 else 0

private theorem cell_value (g : Stack (2^p)) (i : Fin (2^p)) (a : ℕ) :
    rowValue g (cellRow (E := E) i a) = bitE (plane g i a) := by
  by_cases h : a/64 < 65536
  · have eq (b : Bits (roundCount p)) :
        (Pi.single (some (cubeAddress i a h)) 1 : SparseRow E p) (some b) =
          if cubeAddress i a h = b then 1 else 0 := by
        simp [Pi.single_apply, eq_comm]
    simp only [cellRow,h,dite_eq_left,rowValue,LinearMap.coe_mk,AddHom.coe_mk,lhs,
      Pi.single_eq_of_ne (by simp : none ≠ some (cubeAddress i a h)), zero_add,eq,
      ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    unfold bitTable cubeAddress
    simp [low_append,high_append,sliceBit,plane,localWord,h]
  · simp [cellRow,h,plane,localWord,bitE]

private def constantRow (v : E) : SparseRow E p := Pi.single none v

private theorem constant_value (g : Stack (2^p)) (v : E) :
    rowValue g (constantRow v) = v := by simp [rowValue,constantRow,lhs]

private def portRow (i : Fin (2^p)) (t : Table) (r : ℕ) : RowConstraints.Form → SparseRow E p
  | .affine c s => constantRow (bitE c) + ∑ x ∈ s, match x with
    | .inl j => cellRow i (columnOffset t r j)
    | .inr j => constantRow (bitE (publicBit t r j))
  | _ => 0

private def affine : RowConstraints.Form → Bool | .affine .. => true | _ => false

private theorem port_value (g : Stack (2^p)) (i : Fin (2^p)) (t : Table) (r : ℕ)
    (w : RowConstraints.Form) (ok : affine w = true) :
    rowValue g (portRow i t r w) = w.value (fun x =>
      (bitE (Sum.elim (column g i t r) (publicBit t r) x) : E)) := by
  cases w with
  | plus | times => contradiction
  | affine c s =>
    simp only [portRow, map_add, map_sum, constant_value, RowConstraints.Form.value, bitE]
    congr 1
    apply sum_congr rfl
    intro x _
    cases x with
    | inl j => exact cell_value ..
    | inr j => exact constant_value ..

def pinRow (i : Fin (2^p)) : WireSource → SparseRow E p
  | .zero => 0
  | .bit a => cellRow i a
  | .portBit t r k b => portRow i t r (RowConstraints.portAt t k b).form

private def validTap : WireSource → Prop
  | .portBit t _ k b => affine (RowConstraints.portAt t k b).form = true
  | _ => True

private theorem tap_value (g : Stack (2^p)) (i : Fin (2^p)) (a : WireSource) (ha : validTap a) :
    rowValue g (pinRow i a) = linearRead (E := E) g i a := by
  cases a with
  | zero => exact map_zero _
  | bit => exact cell_value ..
  | portBit => exact port_value _ _ _ _ _ ha

private theorem derived_valid (k : Derived) (b : ℕ) (hb : b < k.width) :
    affine (RowConstraints.portAt k.table k.key b).form = true := by
  have cert : (List.range k.width).all (fun j =>
      affine (RowConstraints.portAt k.table k.key j).form) = true := by cases k <;> decide +kernel
  exact List.all_eq_true.mp cert b (List.mem_range.mpr hb)

private theorem valid_pair (f : Family) (r b : ℕ) (h : f.active r b) :
    validTap (f.pins r b).1 ∧ validTap (f.pins r b).2 := by
  cases f <;> simp only [Family.pins] <;> (try split_ifs) <;> constructor <;> first
    | trivial
    | exact derived_valid .digit b h.2
    | exact derived_valid .xaNext b h.2
    | exact derived_valid .scNext b h.2
    | exact derived_valid .sbNext b h.2

def familyRow (f : Family) (i : Fin (2^p)) (j : Fin (2^localDim f)) : SparseRow E p :=
  match taps f j with
  | some (a,b) => pinRow i a + pinRow i b
  | none => 0

theorem familyRow_value (g : Stack (2^p)) (f : Family) (i : Fin (2^p)) (j : Fin (2^localDim f)) :
    rowValue g (familyRow f i j) = residual (E := E) g i f j := by
  simp only [familyRow, residual, taps, nativePair_eq]
  split_ifs with h
  · obtain ⟨a,b⟩ := valid_pair _ _ _ ((emitted_iff ..).mp h)
    exact (map_add ..).trans (congrArg₂ _ (tap_value g i _ a) (tap_value g i _ b))
  · exact map_zero _

/-- Families accumulate the same equality weight in the matrix and its RHS. -/
def foldRows {d : ℕ} (hd : d ≤ locationDim) (x : Fin (drawDim p) → E)
    (rows : Fin (2^p) → Fin (2^d) → SparseRow E p) : SparseRow E p :=
  ∑ b : Bits (d+p), weight (x ∘ coordinates hd) b •
    rows (address p (fun i => b (i.natAdd d))) (address d (fun j => b (j.castAdd p)))

private theorem fold_value {d : ℕ} (g : Stack (2^p)) (hd : d ≤ locationDim)
    (x : Fin (drawDim p) → E) (rows : Fin (2^p) → Fin (2^d) → SparseRow E p) :
    rowValue g (foldRows hd x rows) =
      eval x (weighted hd (fun i j => rowValue g (rows i j))) := by
  simp [foldRows,weighted,eval_interpolate,mul_comm]

/-- The prior supplies public coefficients for the externally defined Keccak,
opening and boundary relations. The retained wiring rows come from families. -/
def termRow (rows : Claims (SparseRow E p) p) (x : Fin (drawDim p) → E) :
    ThetaTerm → SparseRow E p
  | .wiring s => match slot s with
    | .pins f => foldRows (local_le f) x (familyRow f)
    | .reserved => 0
    | .permutationHead => foldRows (d := 10) (by decide) x (fun i j =>
        if j.val / 32 < 22 ∧ j.val % 32 < 25 then rows.head i j else 0)
    | .digestLane => foldRows (d := 2) (by decide) x (fun i j => if i.val = 0 then rows.digest j else 0)
  | t => rows.scalar t

def combined (rows : Claims (SparseRow E p) p) (x : Fin (drawDim p) → E) (θ : E) : SparseRow E p :=
  ∑ j : Fin termCount, θ^j.val • termRow rows x (termAt j)

def Claims.map {A B : Type*} (f : A → B) (c : Claims A p) : Claims B p :=
  ⟨fun i j => f (c.head i j), fun j => f (c.digest j), fun t => f (c.scalar t)⟩

def targets (rows : Claims (SparseRow E p) p) := rows.map (fun q => q none)
def truths (g : Stack (2^p)) (rows : Claims (SparseRow E p) p) := rows.map (lhs g)

private theorem value_eq_error [CharP E 2] (g : Stack (2^p)) (q : SparseRow E p) :
    rowValue g q = q none - lhs g q := by simp [rowValue, sub_eq_add_neg, CharTwo.neg_eq]

private theorem term_value [CharP E 2] (g : Stack (2^p)) (rows : Claims (SparseRow E p) p)
    (x : Fin (drawDim p) → E) (t : ThetaTerm) :
    rowValue g (termRow rows x t) = eval x (discrepancy g (targets rows) (truths g rows) t) := by
  cases t with
  | wiring s =>
    simp only [termRow, discrepancy]
    cases slot s with
    | reserved => simp
    | pins f => simp only [fold_value,familyRow_value]
    | permutationHead | digestLane =>
      rw [fold_value]
      congr 2
      funext i j
      split_ifs <;> first | exact value_eq_error .. | exact map_zero _
  | _ => exact (value_eq_error ..).trans (eval_C ..).symm

/-- The joint bad event is equality of the verifier's RHS and its Boolean
sumcheck sum over the extracted stack, for the very same combined matrix. -/
theorem batchError_eq [CharP E 2] (g : Stack (2^p)) (rows : Claims (SparseRow E p) p)
    (x : Fin (drawDim p) → E) (θ : E) :
    batchError g (targets rows) (truths g rows) x θ =
      (combined rows x θ) none -
      ∑ b, eval (vertex b) (productPoly g (fun k => combined rows x θ (some k))) := by
  simp_rw [product_at]
  change _ = (combined rows x θ) none - lhs g (combined rows x θ)
  rw [← value_eq_error]
  simp [combined, term_value, batchError, powers_eval, mul_comm]
  rfl

theorem linearConsistency_joint_bad_le [CharP E 2] [Fintype E] [DecidableEq E] (g : Stack (2^p))
    (rows : Claims (SparseRow E p) p)
    (bad : ∃ t, FalseTerm g (targets rows) (truths g rows) t) :
    (univ.filter (fun z : (Fin (drawDim p) → E) × E =>
      (combined rows z.1 z.2) none =
      ∑ b, eval (vertex b) (productPoly g (fun k => combined rows z.1 z.2 (some k))))).card ≤
      (drawDim p + batchDegree) * Fintype.card E ^ drawDim p := by
  simpa only [batchError_eq,sub_eq_zero] using joint_residual_bad_le g _ _ bad

end
end MldsaGkr.Reduction.LinearConsistency
