import MldsaGkr.Bridge.MatrixRows.Rows
import MldsaGkr.Bridge.BallPrefix

namespace MldsaGkr.Bridge.BallCells
open Records MldsaGkr.Rows MldsaGkr.Rows.Gates MLDSA.Lemmas.ZEncoding

abbrev Cell := Bool × Bool

variable {P : Nat} (g : Stack P) (p : Fin P)

def sj (t : Fin 40) (b : Nat) :=
  MatrixRows.plane g p (2752896 + 64*b + t.val)

def col (t : Fin 40) (k : Fin 256) (b : Nat) :=
  if b < 11 then sj g p t b
  else MatrixRows.plane g p (557056 + 16384*(b-11) + 256*t.val + k.val)

def pub (t : Fin 40) (k : Fin 256) (b : Nat) :=
  if b < 8 then k.val.testBit b else decide (t.val < 39 ∧ 217+t.val = k.val)

def index (t : Fin 40) : Fin 256 := ⟨bitValue (sj g p t) 8, bitValue_lt _ _⟩
def claimed (t : Fin 40) : Cell := (sj g p t 9, sj g p t 10)
def current (t : Fin 40) (k : Fin 256) : Cell := (col g p t k 11, col g p t k 12)
def signed (s : Bool) : Cell := (!s, s)

def nextCell (t : Fin 40) (k : Fin 256) : Cell :=
  let c := col g p t k
  let xs := port "nxt" ((SparseBall c (pub t k)).read c 13).2
  (xs[0]!, xs[1]!)

structure SBRows : Prop where
  accept : ∀ t k, let c := col g p t k
    (SparseBall c (pub t k)).accepts (wires c 13 11) (fun _ => True)
  seed : ∀ k, current g p 0 k = (false, false)
  copy : ∀ (t : Fin 39) k, current g p t.succ k = nextCell g p t.castSucc k

private theorem eval_fold (xs : List Bool) (a : Bool) :
    (xs.foldlM andBit a).eval = (a && xs.all id) := by
  induction xs generalizing a with
  | nil => cases a <;> rfl
  | cons b bs ih =>
    simp only [List.foldlM_cons, Program.eval_bind, eval_and, ih, List.all_cons]
    exact Bool.and_assoc ..

private theorem eqc_byte (xs ys : List Bool) (hx : xs.length = 8) (hy : ys.length = 8) :
    (eqc xs ys).eval = decide (xs = ys) := by
  let eqs := xs.zipWith (fun x y => ~~~(x ^^^ y)) ys
  have hlen : eqs.length = 8 := by simp [eqs, hx, hy]
  have h : (eqc xs ys).eval = eqs.all id := by
    change (eqs.tail.foldlM andBit (eqs.headD false)).eval = _
    rw [eval_fold]
    cases he : eqs with
    | nil => simp [he] at hlen
    | cons => rfl
  rw [h]
  change (List.all (xs.zipWith _ ys) id) = _
  have len := hx.trans hy.symm
  clear h hlen eqs hx hy
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      cases x <;> cases y <;> simp_all +decide

private theorem selector (x y e : Bool) :
    x ^^^ (e &&& (x ^^^ y)) = (if e then y else x) := by
  cases x <;> cases y <;> cases e <;> rfl

variable {g p}

/-- The selected row checks both SampleIndex bits. Each update copies first and writes the sign last. -/
theorem row_step (rows : SBRows g p) (t : Fin 39) (k : Fin 256) :
    let r := t.castSucc
    (index g p r = k → claimed g p r = current g p r k) ∧
    nextCell g p r k = if index g p r = k then signed (sj g p r 8)
      else if 217+t.val = k.val then claimed g p r else current g p r k := by
  let r := t.castSucc
  let c := col g p r k
  let u := pub r k
  let j := index g p r
  have jb : wires c 0 8 = bits j.val 8 := by
    apply List.map_congr_left
    intro b hb
    have lt := List.mem_range.mp hb
    simpa [c, col, show b < 11 by lia, j, index] using (bitValue_testBit (sj g p r) 8 b lt).symm
  have kb : wires u 0 8 = bits k.val 8 := by
    apply List.map_congr_left
    intro b hb
    simp [u, pub, List.mem_range.mp hb]
  have eqj : (eqc (wires c 0 8) (wires u 0 8)).eval = decide (j = k) := by
    rw [jb, kb, eqc_byte _ _ (by simp) (by simp)]
    apply decide_eq_decide.mpr
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    simpa only [value_bits_lt _ 8 j.isLt, value_bits_lt _ 8 k.isLt] using congrArg value e
  obtain ⟨zeros, read⟩ := accepted_eval (c := SparseBall c u) (rows.accept r k)
  have step := congrArg (fun ps => ((port "nxt" ps)[0]!, (port "nxt" ps)[1]!)) read
  simp only [SparseBall, Program.eval_allocate, sb, Program.eval_bind, Program.eval_pure, eqj, eval_and] at zeros step
  change (∀ b ∈ [decide (j = k) &&& (c 11 ^^^ c 9), decide (j = k) &&& (c 12 ^^^ c 10)], b = false) at zeros
  let pick (e x y : Bool) := x ^^^ (e &&& (x ^^^ y))
  let mid (x : Nat) := pick (u 8) (c (11+x)) (c (9+x))
  change nextCell g p r k =
    (pick (decide (j = k)) (mid 0) (~~~(c 8)), pick (decide (j = k)) (mid 1) (c 8)) at step
  constructor
  · intro sel
    have same (x y : Bool) (zero : decide (j = k) &&& (x ^^^ y) = false) : y = x := by
      rw [show decide (j = k) = true from decide_eq_true sel] at zero
      cases x <;> cases y <;> trivial
    exact Prod.ext (same _ _ (zeros _ (List.Mem.head _)))
      (same _ _ (zeros _ (List.Mem.tail _ (List.Mem.head _))))
  · change nextCell g p r k = if j = k then _ else _
    simp only [mid, pick, selector] at step
    have eqi : u 8 = decide (217+t.val = k.val) := by simp [u, pub, r, t.isLt]
    rw [step, eqi]
    by_cases hj : j = k <;> by_cases hi : 217+t.val = k.val <;> simp [hj, hi] <;> rfl

end MldsaGkr.Bridge.BallCells
