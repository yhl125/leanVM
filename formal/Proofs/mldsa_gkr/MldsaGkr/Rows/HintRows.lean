import MldsaGkr.Rows.Endpoints

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.Parametric MLDSA.Lemmas.Parametric.Hints Gates
variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def polyBits (k : Nat) (flags : List B) : List B :=
  (List.range 3).map fun b =>
    ((List.range (k-1)).filter (fun j => (j+1) % 2^b == 0)).foldl
      (fun acc j => acc ^^^ flags[j]!) default

def conjunction (xs : List B) : Program B B :=
  xs.tail.foldlM andBit (xs.headD (~~~(default : B)))

def hintWords (p : Params) (e : Nat → List B) (y py sb : List B) (nz : B) : Program B (Outputs B) := do
  let g ← sequence (fun i => do return (← sub 8 sb (e (i+1))).2) (List.range p.k)
  let ne ← sequence (fun i => do return ~~~(← eqc (e (i+1)) sb)) (List.range (p.k-1))
  let nf ← conjunction ne
  let last := g.getLastD default
  let active := ~~~last
  let an ← andBit active nf
  let (_, ge) ← sub 8 py y
  let prev ← andBit nz ge
  return ((an &&& prev) :: y.map (last &&& ·),
    [("e",(List.range p.k).flatMap fun i => e (i+1)),("y",y),("py",py),("sb",sb),
     ("nz",[nz]),("active",[active]),("poly",polyBits p.k g)])

def hintMask (p : Params) := 2^(16*p.k+1)-1

def hintRow (p : Params) (raw : Bytes) (s : Fin 128) (y py : UInt8) : Circuit Bool :=
  (hintWords p (endWires p raw) (bits y.toNat 8) (bits py.toNat 8)
    (bits s.val 8) (decide (s.val ≠ 0))).allocate (hintMask p)

def entry (ps : Ports Bool) : Option (Nat × Nat) :=
  if (port "active" ps).headD false then some (value (port "poly" ps), value (port "y" ps))
  else none

def flags (p : Params) (raw : Bytes) (s : Nat) :=
  (List.range p.k).map fun j => decide (endpoint p.ω raw (j+1) ≤ s)

def token (p : Params) (raw : Bytes) (s y : Nat) : Option (Nat × Nat) :=
  if s < endpoint p.ω raw p.k then some (value (polyBits p.k (flags p raw s)), y) else none

def CellOK (p : Params) (raw : Bytes) (s y py : Nat) : Prop :=
  (s ≠ 0 → s < endpoint p.ω raw p.k →
    (∀ i < p.k-1, endpoint p.ω raw (i+1) ≠ s) → py < y) ∧
  (endpoint p.ω raw p.k ≤ s → y = 0)

theorem conjunction_eval (xs : List Bool) : (conjunction xs).eval = xs.all id := by
  rw [conjunction, eval_ands]
  cases xs <;> rfl

theorem slot_iff (p : Params) (hp : Wide p) (raw : Bytes) (s : Fin 128) (y py : UInt8)
    (tag : Option (Nat × Nat)) :
    (∃ aux, (hintRow p raw s y py).accepts aux fun ps => tag = entry ps) ↔
    CellOK p raw s.val y.toNat py.toNat ∧ tag = token p raw s.val y.toNat := by
  have slt : s.val < 2^8 := by omega
  have last : (flags p raw s.val).getLastD default = decide (endpoint p.ω raw p.k ≤ s.val) := by
    rcases hp with rfl | rfl <;> rfl
  have output (a b c d f : List Bool) (active : Bool) (t : List Bool) :
      entry [("e",a),("y",b),("py",c),("sb",d),("nz",f),("active",[active]),("poly",t)] =
        (if active then some (value t, value b) else none) := rfl
  have pad (g : Bool) : (∀ b ∈ (bits y.toNat 8).map (g && ·), b = false) ↔
      (g = true → y.toNat = 0) := by
    cases g
    · simp
    · change (∀ b ∈ (bits y.toNat 8).map id, b = false) ↔ (true = true → y.toNat = 0)
      simp only [List.map_id, true_implies]
      constructor
      · intro h
        have hz (bs : List Bool) (he : ∀ b ∈ bs, b = false) : value bs = 0 := by
          induction bs with
          | nil => rfl
          | cons a as ih => simp [value, he a (by simp), ih (fun b hb => he b (by simp [hb]))]
        simpa only [value_bits_lt _ _ y.toNat_lt] using hz _ h
      · intro h; rw [h]; decide
  rw [Program.exists_accepts]
  simp (disch := first | assumption | apply endpoint_lt | simp) only [hintRow, Program.eval_allocate,
    hintWords, endWires, Program.eval_bind, Program.eval_pure, eval_and, map_eval, conjunction_eval,
    eqc_bits _ _ (endpoint_lt p raw _) slt, Gates.eval_sub, value_bits_lt _ _ (endpoint_lt p raw _), value_bits_lt _ _ slt,
    value_bits_lt _ _ y.toNat_lt, value_bits_lt _ _ py.toNat_lt, output, not_bool, and_bool]
  unfold flags at last
  rw [last]
  have all (f : Nat → Bool) : ((List.range (p.k-1)).map f).all id = true ↔
      ∀ i < p.k-1, f i = true := by simp [List.all_eq_true]
  simp only [List.mem_cons, forall_eq_or_imp, pad, CellOK, token, flags]
  simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Bool.not_eq_true', all, decide_eq_true_eq,
    not_le]
  apply and_congr_left'
  apply and_congr_left'
  grind

theorem poly_value (p : Params) (hp : Wide p) :
    ∀ i : Fin p.k, value (polyBits p.k ((List.range p.k).map fun j => decide (j < i.val))) = i.val := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem token_eq (p : Params) (hp : Wide p) (raw : Bytes) (b : Bounds p raw) (i s y : Nat)
    (hi : i < p.k) (hs : Interval p raw i s) : token p raw s y = some (i,y) := by
  have active := hs.2.trans_le (monotone b hi le_rfl)
  have eq : flags p raw s = (List.range p.k).map fun j => decide (j < i) := by
    apply List.map_congr_left
    intro j hj
    apply decide_eq_decide.mpr
    constructor
    · intro he
      by_contra bad
      have hm := monotone b (Nat.succ_le_succ (Nat.le_of_not_gt bad)) (List.mem_range.mp hj)
      exact hs.2.not_ge (hm.trans he)
    · intro h
      exact (monotone b h hi.le).trans hs.1
  rw [token, ite_eq_left active, eq, poly_value p hp ⟨i, hi⟩]

theorem token_iff (p : Params) (hp : Wide p) (raw : Bytes) (b : Bounds p raw) (i j s y : Nat) :
    token p raw s y = some (i,j) ↔ i < p.k ∧ Interval p raw i s ∧ y = j := by
  constructor
  · intro h
    have act : s < endpoint p.ω raw p.k := by
      by_contra ne
      simp [token, ne] at h
    obtain ⟨i',hi,hs⟩ := locate (p := p) (raw := raw) act
    rw [token_eq p hp raw b i' s y hi hs] at h
    cases h
    exact ⟨hi,hs,rfl⟩
  · rintro ⟨hi,hs,rfl⟩
    exact token_eq p hp raw b i s y hi hs

end MldsaGkr.Rows.Parametric
