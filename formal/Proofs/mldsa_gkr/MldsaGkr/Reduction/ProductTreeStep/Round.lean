module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring

public section

namespace MldsaGkr.Reduction.ProductTreeStep
open Polynomial
noncomputable section
variable {E : Type*} [Field E]

abbrev Table (E : Type*) := Nat → E
def lo (a : Table E) (i : Nat) := a (2*i)
def hi (a : Table E) (i : Nat) := a (2*i+1)
def parent (a : Table E) := fun i => lo a i * hi a i

def blend (t a b : E) := (1-t)*a + t*b
def fold (t : E) (a : Table E) := fun i => blend t (lo a i) (hi a i)

/-- Boolean addresses and their equality weights, with the head the low bit. -/
def pack : List E → List (Nat × E)
  | [] => [(0, 1)]
  | r :: rs => (pack rs).flatMap fun (i,w) => [(2*i, w*(1-r)), (2*i+1, w*r)]

def weighted (s : List (Nat × E)) (a : Table E) := (s.map fun (i,w) => w * a i).sum
def mle (rs : List E) (a : Table E) := weighted (pack rs) a

@[simp] theorem mle_nil (a : Table E) : mle [] a = a 0 := by simp [mle, weighted, pack]

theorem mle_fold (r : E) (rs : List E) (a : Table E) : mle (r::rs) a = mle rs (fold r a) := by
  unfold mle
  simp only [pack]
  induction pack rs with
  | nil => simp [weighted]
  | cons iw s ih =>
    obtain ⟨i,w⟩ := iw
    simp only [weighted, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, fold, blend, lo, hi] at ih ⊢
    rw [ih]
    ring

private theorem mle_linear (rs : List E) (a b : Table E) (u v : E) :
    mle rs (fun i => u*a i + v*b i) = u*mle rs a + v*mle rs b := by
  unfold mle weighted
  induction pack rs with
  | nil => simp
  | cons iw s ih =>
    obtain ⟨i,w⟩ := iw
    simp only [List.map_cons, List.sum_cons] at *
    rw [ih]
    ring

theorem mle_cons (r : E) (rs : List E) (a : Table E) :
    mle (r::rs) a = blend r (mle rs (lo a)) (mle rs (hi a)) := by
  rw [mle_fold]
  exact mle_linear rs _ _ _ _

/-- After a prefix of fresh draws, a and b are the two separately folded tables. -/
def partialSum (rs : List E) (a b : Table E) := mle rs (fun i => a i * b i)

def slope (a : Table E) (i : Nat) := hi a i - lo a i
def honest₁ (rs : List E) (a b : Table E) :=
  mle rs (fun i => lo a i * slope b i + lo b i * slope a i)
def honest₂ (rs : List E) (a b : Table E) := mle rs (fun i => slope a i * slope b i)

def quad (c₀ c₁ c₂ : E) : E[X] := C c₀ + C c₁ * X + C c₂ * X^2
def honestPoly (rs : List E) (a b : Table E) :=
  quad (partialSum rs (lo a) (lo b)) (honest₁ rs a b) (honest₂ rs a b)

theorem honest_eval (rs : List E) (a b : Table E) (t : E) :
    (honestPoly rs a b).eval t = partialSum rs (fold t a) (fold t b) := by
  simp only [honestPoly, quad, eval_add, eval_mul, eval_C, eval_X, eval_pow, partialSum,
    honest₁, honest₂]
  have expand (i : Nat) : fold t a i * fold t b i =
      1 * (1 * (lo a i * lo b i) + t * (lo a i * slope b i + lo b i * slope a i)) +
      t^2 * (slope a i * slope b i) := by unfold fold blend slope; ring
  simp_rw [expand]
  rw [mle_linear, mle_linear]
  ring

theorem honest_endpoint (r : E) (rs : List E) (a b : Table E) :
    blend r ((honestPoly rs a b).eval 0) ((honestPoly rs a b).eval 1) =
      partialSum (r::rs) a b := by
  rw [honest_eval, honest_eval]
  simp [partialSum, mle_cons, lo, hi, fold, blend]
  rfl

private theorem quad_endpoint (r a b c : E) :
    blend r ((quad a b c).eval 0) ((quad a b c).eval 1) = a + r*(b+c) := by
  simp [quad, blend]
  ring

variable [CharP E 2]

theorem blend_wire (t a b : E) : blend t a b = a + t*(a+b) := by
  calc
    _ = a + t*(b-a) := by unfold blend; ring
    _ = _ := by rw [CharTwo.sub_eq_add, add_comm b a]

def received (claim r c₁ c₂ : E) := quad (claim + r*(c₁+c₂)) c₁ c₂

theorem received_endpoint (claim r c₁ c₂ : E) :
    blend r ((received claim r c₁ c₂).eval 0) ((received claim r c₁ c₂).eval 1) = claim := by
  rw [received, quad_endpoint, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [CharP E 2] in
private theorem quad_degree (a b c : E) : (quad a b c).natDegree ≤ 2 := by
  unfold quad
  compute_degree

variable [Fintype E] [DecidableEq E]

def agreeing (f g : E[X]) := Finset.univ.filter fun x => f.eval x = g.eval x

omit [CharP E 2] in
theorem agreeing_le {f g : E[X]} (hne : f ≠ g) {d : Nat}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (agreeing f g).card ≤ d := by
  calc
    _ ≤ (f-g).natDegree := by
      apply card_le_degree_of_subset_roots
      intro x hx
      apply (mem_roots (sub_ne_zero.mpr hne)).mpr
      exact (eval_sub ..).trans (sub_eq_zero.mpr (Finset.mem_filter.mp hx).2)
    _ ≤ _ := (natDegree_sub_le ..).trans (max_le hf hg)

theorem normalized_quad_escape (a b d c r u v : E)
    (wrong : c ≠ blend r ((quad a b d).eval 0) ((quad a b d).eval 1)) :
    (agreeing (received c r u v) (quad a b d)).card ≤ 3 := by
  apply le_trans _ (by decide : 2 ≤ 3)
  apply agreeing_le _ (quad_degree ..) (quad_degree ..)
  intro eq
  apply wrong
  rw [← eq]
  exact (received_endpoint c r u v).symm

/-- Two message scalars are fixed before x; the ledger allows three roots. -/
theorem normalized_round_escape (rs : List E) (a b : Table E) (claim r c₁ c₂ : E)
    (wrong : claim ≠ partialSum (r::rs) a b) :
    (agreeing (received claim r c₁ c₂) (honestPoly rs a b)).card ≤ 3 := by
  rw [← honest_endpoint r rs a b] at wrong
  exact normalized_quad_escape _ _ _ _ _ _ _ wrong

def line (a b : E) : E[X] := C a + C (b-a)*X

omit [CharP E 2] [Fintype E] [DecidableEq E] in
theorem line_eval (a b y : E) : (line a b).eval y = blend y a b := by simp [line, blend]; ring

omit [CharP E 2] in
theorem child_draw_escape (v₀ v₁ a b : E) (wrong : v₀ ≠ a ∨ v₁ ≠ b) :
    (agreeing (line v₀ v₁) (line a b)).card ≤ 1 := by
  apply agreeing_le
  · intro eq
    have atEnd (t : E) := congrArg (Polynomial.eval t) eq
    rcases wrong with h | h
    · exact h (by simpa [line_eval, blend] using atEnd 0)
    · exact h (by simpa [line_eval, blend] using atEnd 1)
  all_goals unfold line; compute_degree

end
end MldsaGkr.Reduction.ProductTreeStep
