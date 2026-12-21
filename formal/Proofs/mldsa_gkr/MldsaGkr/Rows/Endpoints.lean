import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.Parametric MLDSA.Lemmas.Parametric.Hints Gates
variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def endWords (p : Params) (e : Nat → List B) : Program B (Outputs B) := do
  let flags ← sequence (fun i => do return ~~~(← sub 8 (e (i+2)) (e (i+1))).2) (List.range (p.k-1))
  let (_, lim) ← sub 8 (constant p.ω 8) (e p.k)
  return (flags ++ [~~~lim], [("e", (List.range p.k).flatMap fun i => e (i+1))])

def endMask (p : Params) := if p.k = 6 then 0xf0ffffffffff else 0xf8ffffffffffffff

def endWires (p : Params) (raw : Bytes) (i : Nat) :=
  bits (endpoint p.ω raw i) 8

def ends (p : Params) (raw : Bytes) : Circuit Bool :=
  (endWords p (endWires p raw)).allocate (endMask p)

def Bounds (p : Params) (raw : Bytes) :=
  (∀ i < p.k, endpoint p.ω raw i ≤ endpoint p.ω raw (i+1)) ∧ endpoint p.ω raw p.k ≤ p.ω

theorem endpoint_lt (p : Params) (raw : Bytes) (i : Nat) : endpoint p.ω raw i < 2^8 := by
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i => exact raw[p.ω+i]!.toNat_lt

theorem end_iff (p : Params) (hp : Wide p) (raw : Bytes) :
    (∃ aux, (ends p raw).accepts aux (fun _ => True)) ↔ Bounds p raw := by
  have lim : p.ω < 2^8 := by rcases hp with rfl | rfl <;> decide
  rw [Program.exists_accepts]
  simp (disch := simp) only [ends, Program.eval_allocate, endWords, endWires, Program.eval_bind,
    Program.eval_pure, map_eval, constant_bits, Gates.eval_sub, value_bits_lt _ _ (endpoint_lt p raw _),
    value_bits_lt _ _ lim, not_bool]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, or_imp, forall_and,
    forall_eq, forall_exists_index, and_imp, Bool.not_eq_false', decide_eq_true_eq, and_true]
  constructor
  · rintro ⟨h, last⟩
    refine ⟨?_, last⟩
    rintro (_ | i) hi
    · exact Nat.zero_le _
    · simpa using (h _ i (by omega) rfl)
  · rintro ⟨h,last⟩
    refine ⟨?_, last⟩
    rintro _ i hi rfl
    simp [h (i+1) (by omega)]

theorem monotone {p : Params} {raw : Bytes} (h : Bounds p raw) {i j : Nat} (ij : i ≤ j) (hj : j ≤ p.k) :
    endpoint p.ω raw i ≤ endpoint p.ω raw j := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    · exact (ih (by omega) (by omega)).trans (h.1 j hj)

def Interval (p : Params) (raw : Bytes) (i s : Nat) :=
  endpoint p.ω raw i ≤ s ∧ s < endpoint p.ω raw (i+1)

theorem locate {p : Params} {raw : Bytes} {s n : Nat} (hs : s < endpoint p.ω raw n) :
    ∃ i < n, Interval p raw i s := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero s hs)
  | succ n ih =>
    by_cases h : s < endpoint p.ω raw n
    · obtain ⟨i,hi,hx⟩ := ih h
      exact ⟨i, by omega, hx⟩
    · exact ⟨n, by omega, by omega, hs⟩

theorem unique_interval {p : Params} {raw : Bytes} {s i j : Nat} (b : Bounds p raw)
    (hi : i < p.k) (hj : j < p.k) (a : Interval p raw i s) (c : Interval p raw j s) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (a.2.not_ge ((monotone b lt hj.le).trans c.1))
  · exact eq
  · exact False.elim (c.2.not_ge ((monotone b gt hi.le).trans a.1))

end MldsaGkr.Rows.Parametric
