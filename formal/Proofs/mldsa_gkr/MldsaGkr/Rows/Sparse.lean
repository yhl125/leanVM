import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Gates

abbrev Cell := Bool × Bool

def shared {B : Type} (width : Nat) (view own : Nat → B) (i : Nat) :=
  if i < width then view i else own (i-width)

def sparsePublic (p : Params) (rank : Nat) (k : Fin 256) (b : Nat) :=
  if b < 8 then k.val.testBit b else decide (rank < p.τ ∧ 256-p.τ+rank = k.val)

def index (sj : Nat → Bool) : Fin 256 := ⟨word sj 0 8, word_lt ..⟩
def claim (sj : Nat → Bool) : Cell := (sj 9, sj 10)
def current (own : Nat → Bool) : Cell := (own 0, own 1)

def sparseOK (p : Params) (rank : Nat) (sj : Nat → Bool) (k : Fin 256) (own : Nat → Bool) :=
  let col := shared 11 sj own
  (SparseBall col (sparsePublic p rank k)).accepts (wires col 13 11) (fun _ => True)

def next (p : Params) (rank : Nat) (sj : Nat → Bool) (k : Fin 256) (own : Nat → Bool) : Cell :=
  let col := shared 11 sj own
  let xs := port "nxt" ((SparseBall col (sparsePublic p rank k)).read col 13).2
  (xs[0]!, xs[1]!)

theorem pick (x y e : Bool) : x ^^^ (e &&& (x ^^^ y)) = (if e then y else x) := by
  cases x <;> cases y <;> cases e <;> rfl

theorem sparse_step (p : Params) (rank : Nat) (sj : Nat → Bool) (k : Fin 256) (own : Nat → Bool)
    (valid : sparseOK p rank sj k own) :
    (index sj = k → claim sj = current own) ∧
    next p rank sj k own = if index sj = k then (!sj 8, sj 8)
      else if rank < p.τ ∧ 256-p.τ+rank = k.val then claim sj else current own := by
  let col := shared 11 sj own
  let u := sparsePublic p rank k
  have jb : wires col 0 8 = bits (index sj).val 8 := word_bits sj 0 8
  have kb : wires u 0 8 = bits k.val 8 := by
    apply List.map_congr_left
    intro b hb
    simp [u, sparsePublic, List.mem_range.mp hb]
  have eqj : (eqc (wires col 0 8) (wires u 0 8)).eval = decide (index sj = k) := by
    rw [jb, kb, eqc_bits _ _ (index sj).isLt k.isLt]
    exact decide_eq_decide.mpr Fin.ext_iff.symm
  obtain ⟨zeros, read⟩ := assigned (c := SparseBall col u) (col := col) (s := 13) (w := 11) valid
  delta SparseBall sb at zeros read
  have step := congrArg (fun ps => ((port "nxt" ps)[0]!, (port "nxt" ps)[1]!)) read
  simp only [Program.eval_allocate, Program.eval_bind, Program.eval_pure, eqj, eval_and] at zeros step
  change (∀ b ∈ [decide (index sj = k) &&& (own 0 ^^^ sj 9),
      decide (index sj = k) &&& (own 1 ^^^ sj 10)], b = false) at zeros
  let sel (e x y : Bool) := x ^^^ (e &&& (x ^^^ y))
  let mid (x : Nat) := sel (u 8) (own x) (sj (9+x))
  change next p rank sj k own =
    (sel (decide (index sj = k)) (mid 0) (~~~(sj 8)), sel (decide (index sj = k)) (mid 1) (sj 8)) at step
  constructor
  · intro h
    have same (x y : Bool) (zero : decide (index sj = k) &&& (x ^^^ y) = false) : y = x := by
      rw [decide_eq_true h] at zero
      cases x <;> cases y <;> trivial
    exact Prod.ext (same _ _ (zeros _ (List.Mem.head _)))
      (same _ _ (zeros _ (List.Mem.tail _ (List.Mem.head _))))
  · simp only [mid, sel, pick] at step
    rw [step, show u 8 = decide (rank < p.τ ∧ 256-p.τ+rank = k.val) by rfl]
    by_cases hj : index sj = k <;> by_cases hi : rank < p.τ ∧ 256-p.τ+rank = k.val <;>
      simp [hj, hi] <;> rfl

def signedBits (x : Cell) (b : Nat) : Bool :=
  if b = 0 then x.1 else if 13 ≤ b then x.2 else false

theorem sparse_range (p : Params) (sj : Nat → Nat → Bool) (own : Nat → Fin 256 → Nat → Bool)
    (ok : ∀ r ≤ p.τ, ∀ k, sparseOK p r (sj r) k (own r k))
    (seed : ∀ k, current (own 0 k) = (false,false))
    (link : ∀ r < p.τ, ∀ k, current (own (r+1) k) = next p r (sj r) k (own r k)) :
    ∀ r ≤ p.τ, ∀ k,
      let x := current (own r k)
      let z := (x.1.toNat : Int) - x.2.toNat
      (x.1 && x.2) = false ∧ -1 ≤ z ∧ z ≤ 1 ∧
      bitValue (signedBits x) 23 < q ∧ (bitValue (signedBits x) 23 : Zq) = (z : Zq) := by
  have good (r : Nat) (hr : r ≤ p.τ) (k : Fin 256) :
      let x := current (own r k)
      (x.1 && x.2) = false := by
    induction r generalizing k with
    | zero => simp [seed]
    | succ r ih =>
      have step := sparse_step p r (sj r) k _ (ok r (by omega) k)
      have cp := (sparse_step p r (sj r) _ _ (ok r (by omega) (index (sj r)))).1 rfl
      rw [link r hr k, step.2, cp]
      split_ifs
      · cases sj r 8 <;> rfl
      · exact ih (by omega) _
      · exact ih (by omega) _
  have cases_ok : ∀ x : Bool × Bool, (x.1 && x.2) = false →
      let z := (x.1.toNat : Int) - x.2.toNat;
      -1 ≤ z ∧ z ≤ 1 ∧ bitValue (signedBits x) 23 < q ∧
        (bitValue (signedBits x) 23 : Zq) = (z : Zq) := by decide +kernel
  exact fun r hr k => ⟨good r hr k, cases_ok _ (good r hr k)⟩

end MldsaGkr.Rows.Parametric
