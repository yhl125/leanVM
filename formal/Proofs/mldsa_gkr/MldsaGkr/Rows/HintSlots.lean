import MldsaGkr.Rows.Arithmetic
import MldsaGkr.Rows.Templates

namespace MldsaGkr.Rows
namespace Hints
open Gates MLDSA.Spec

def byteCol (xs : List UInt8) (i : Nat) := xs[i/8]!.toNat.testBit (i%8)
def endpoint (raw : Bytes) (i : Nat) := raw[ω+i]!
def endpoints (raw : Bytes) := [endpoint raw 0, endpoint raw 1, endpoint raw 2, endpoint raw 3]
def count (raw : Bytes) (i : Nat) := (endpoint raw i).toNat

def Bounds (y : Bytes) : Prop :=
  count y 0 ≤ count y 1 ∧ count y 1 ≤ count y 2 ∧ count y 2 ≤ count y 3 ∧ count y 3 ≤ 80

def endpointRow (y : Bytes) := HintEnds (byteCol (endpoints y))

def slotRow (raw : Bytes) (s : Fin 128) (y py : UInt8) :=
  HintDecode (byteCol (endpoints raw ++ [y,py])) fun i =>
    if i < 8 then s.val.testBit i else decide (s.val ≠ 0)

def entry (ps : Ports Bool) : Option (Nat × Nat) :=
  if (port "active" ps).headD false then some (value (port "poly" ps), value (port "y" ps))
  else none

def bucket (y : Bytes) (s : Nat) :=
  if s < count y 0 then 0 else if s < count y 1 then 1 else if s < count y 2 then 2 else 3

def OrderedAt (y : Bytes) (s a prev : Nat) : Prop :=
  s ≠ 0 → s < count y 3 → s ≠ count y 0 → s ≠ count y 1 → s ≠ count y 2 → prev < a

private theorem not_bool (x : Bool) : (~~~x) = !x := rfl
private theorem and_bool (x y : Bool) : (x &&& y) = (x && y) := rfl

private theorem eval_ands (xs : List Bool) (acc : Bool) :
    (xs.foldlM andBit acc).eval = (acc && xs.all id) := by
  induction xs generalizing acc with
  | nil => cases acc <;> rfl
  | cons a as ih => simp [List.foldlM_cons, ih, and_bool, Bool.and_assoc]

private theorem eqs_all (xs ys : List Bool) (h : xs.length = ys.length) :
    ((xs.zipWith (fun x y => ~~~(x ^^^ y)) ys).all id) = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hh : xs.length = ys.length := by simpa using h
      cases x <;> cases y <;> simp +decide [ih _ hh]

private theorem eqc_bits (x y : Nat) (hx : x < 256) (hy : y < 256) :
    (eqc (bits x 8) (bits y 8)).eval = decide (x = y) := by
  let eqs := (bits x 8).zipWith (fun x y => ~~~(x ^^^ y)) (bits y 8)
  have hlen : eqs.length = 8 := by simp [eqs]
  have hh : (eqc (bits x 8) (bits y 8)).eval = eqs.all id := by
    change (eqs.tail.foldlM andBit (eqs.headD false)).eval = _
    rw [eval_ands]
    cases hq : eqs with
    | nil => simp [hq] at hlen
    | cons => rfl
  rw [hh, eqs_all _ _ (by simp)]
  apply decide_eq_decide.mpr
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  simpa only [value_bits_lt x 8 hx, value_bits_lt y 8 hy] using congrArg value e

private theorem zeros_bits (x : UInt8) :
    (∀ b ∈ bits x.toNat 8, b = false) ↔ x.toNat = 0 := by
  constructor
  · intro h
    have hz (bs : List Bool) (he : ∀ b ∈ bs, b = false) : value bs = 0 := by
      induction bs with
      | nil => rfl
      | cons a as ih => simp [value, he a (by simp), ih (fun b hb => he b (by simp [hb]))]
    simpa only [value_bits_lt _ _ x.toNat_lt] using hz _ h
  · intro h; rw [h]; decide

theorem he_ok (raw : Bytes) :
    (∃ aux, (endpointRow raw).accepts aux (fun _ => True)) ↔ Bounds raw := by
  rw [Program.exists_accepts]
  let e := count raw
  have parts : he (byteCol (endpoints raw)) =
      heWords (bits (e 0) 8) (bits (e 1) 8) (bits (e 2) 8) (bits (e 3) 8) := by rfl
  have lt (i : Nat) : e i < 2^8 := (endpoint raw i).toNat_lt
  simp (disch := simp) only [endpointRow, HintEnds, Program.eval_allocate, parts, heWords,
    Program.eval_bind, Program.eval_pure, constant_bits, eval_sub, value_bits_lt _ 8 (lt _),
    not_bool]
  change _ ↔ e 0 ≤ e 1 ∧ e 1 ≤ e 2 ∧ e 2 ≤ e 3 ∧ e 3 ≤ 80
  simp [value_bits]

private theorem decoded_poly (raw : Bytes) (s : Nat) (h : Bounds raw) :
    value [decide (count raw 0 ≤ s) ^^^ decide (count raw 1 ≤ s) ^^^ decide (count raw 2 ≤ s),
           decide (count raw 1 ≤ s)] = bucket raw s := by
  obtain ⟨hab,hbc,_,_⟩ := h
  unfold bucket
  split_ifs with ha hb hc
  · have h1 : ¬count raw 1 ≤ s := by lia
    have h2 : ¬count raw 2 ≤ s := by lia
    simp only [show ¬count raw 0 ≤ s by lia, h1, h2, decide_false]; rfl
  · have h2 : ¬count raw 2 ≤ s := by lia
    simp only [show count raw 0 ≤ s by lia, show ¬count raw 1 ≤ s by lia, h2,
      decide_true, decide_false]; rfl
  · simp only [show count raw 0 ≤ s by lia, show count raw 1 ≤ s by lia,
      show ¬count raw 2 ≤ s by lia, decide_true, decide_false]; rfl
  · simp only [show count raw 0 ≤ s by lia, show count raw 1 ≤ s by lia,
      show count raw 2 ≤ s by lia, decide_true]; rfl

theorem hd_ok (raw : Bytes) (s : Fin 128) (y py : UInt8) (tag : Option (Nat × Nat))
    (h : Bounds raw) :
    (∃ aux, (slotRow raw s y py).accepts aux fun ps => tag = entry ps) ↔
      OrderedAt raw s.val y.toNat py.toNat ∧ (count raw 3 ≤ s.val → y.toNat = 0) ∧
      tag = (if s.val < count raw 3 then some (bucket raw s.val, y.toNat) else none) := by
  let e := count raw
  let sb := bits s.val 8
  let yb := bits y.toNat 8
  have parts : hd (byteCol (endpoints raw ++ [y,py]))
      (fun i => if i < 8 then s.val.testBit i else decide (s.val ≠ 0)) =
      hdWords (bits (e 0) 8) (bits (e 1) 8) (bits (e 2) 8) (bits (e 3) 8)
        yb (bits py.toNat 8) sb (decide (s.val ≠ 0)) := by rfl
  have lt (i : Nat) : e i < 256 := (endpoint raw i).toNat_lt
  have slt : s.val < 256 := by lia
  have output (a b c d f : List Bool) (active : Bool) (p : List Bool) :
      entry [("e",a),("y",b),("py",c),("sb",d),("nz",f),("active",[active]),("poly",p)] =
        (if active then some (value p, value b) else none) := rfl
  rw [Program.exists_accepts]
  simp (disch := first | assumption | apply lt | simp) only [slotRow, HintDecode, Program.eval_allocate,
    parts, hdWords, Program.eval_bind, Program.eval_pure, eval_and, sb, yb, eqc_bits,
    eval_sub, value_bits_lt _ 8 (lt _), value_bits_lt _ 8 slt, value_bits_lt _ _ y.toNat_lt,
    value_bits_lt _ _ py.toNat_lt, output, not_bool, and_bool]
  have pad (g : Bool) : (∀ b ∈ (bits y.toNat 8).map (g && ·), b = false) ↔
      (g = true → y.toNat = 0) := by
    cases g
    · simp
    · simpa using zeros_bits y
  simp only [List.mem_cons, forall_eq_or_imp, pad, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]
  unfold OrderedAt
  simp only [Bool.eq_false_iff, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, ne_eq, not_le]
  dsimp only [e]
  rw [decoded_poly raw s.val h]
  grind

end Hints
end MldsaGkr.Rows
