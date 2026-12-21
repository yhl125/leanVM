import MldsaGkr.Rows.CarrySave
import MldsaGkr.Rows.Reduction
import MldsaGkr.Rows.Windows

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec

def piece (b : Nat → Bool) (j : Nat) := word b (4*j) (width (decide (j = 5)))

theorem pieces (b : Nat → Bool) :
    word b 0 23 = piece b 0 + 16*piece b 1 + 256*piece b 2 + 4096*piece b 3 +
      65536*piece b 4 + 1048576*piece b 5 := by
  let w (i : Nat) := wires b (4*i) (width (decide (i = 5)))
  have h : wires b 0 23 = w 0 ++ w 1 ++ w 2 ++ w 3 ++ w 4 ++ w 5 := by rfl
  have hv (i : Nat) : value (w i) = piece b i := by
    unfold w piece
    rw [word_bits, value_bits_lt _ _ (word_lt ..)]
  have hn (i : Nat) : (w i).length = width (decide (i = 5)) := by simp [w, wires]
  have e := congrArg value h
  rw [word_bits, value_bits_lt _ _ (word_lt ..)] at e
  simp [hv, hn, width] at e
  rw [e]
  ring

def contribution (z : Nat) (b : Nat → Bool) (j : Nat) := table z j (piece b j)

theorem contributions (z : Nat) (b : Nat → Bool) :
    let f := contribution z b
    (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) % q = (z*word b 0 23) % q := by
  have modsum (a c d e f g : Nat) : (a%q+c%q+d%q+e%q+f%q+g%q)%q = (a+c+d+e+f+g)%q := by
    simp only [Nat.add_mod, Nat.mod_mod]
  simp only [contribution, table, modsum]
  rw [pieces]
  congr 1
  ring

def windowOK (z : Nat) (b : Nat → Bool) (s : Nat → List Bool) (j : Nat) :=
  let last := decide (j = 5)
  ∃ aux, Circuit.accepts (selectWindow last (wires b (4*j) (width last))) aux
    (fun ps => s j = selection z j last (port "oh" ps))

def butterflyWords {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (a : List B) (s : Nat → List B) : Program B (Outputs B) := do
  let r ← six (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
  let t ← fold r
  return ([], [("ap", ← plus a t), ("bp", ← minus a t)])

def butterfly {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (a : List B) (s : Nat → List B) :=
  (butterflyWords a s).allocate
    0x3ffffffffffffffffdfffffdfffffffffff7fffff7fffffffffffffe3fffff9fffffffffffffffff

theorem butterfly_iff (a z : Nat) (ha : a < 2^23) (b : Nat → Bool)
    (s : Nat → List Bool) (ap bp : List Bool) :
    let t := (z*word b 0 23) % q
    ((∀ j < 6, windowOK z b s j) ∧ ∃ aux, Circuit.accepts (butterfly (bits a 23) s) aux
      (fun ps => ap = port "ap" ps ∧ bp = port "bp" ps)) ↔
    (∀ j < 6, s j = bits (contribution z b j) 23) ∧
      ap = bits (sumWord a t) 23 ∧ bp = bits (diffWord a t) 23 := by
  have win (j : Nat) : windowOK z b s j ↔ s j = bits (contribution z b j) 23 := by
    unfold windowOK
    dsimp only
    rw [word_bits]
    exact window_iff z j _ _ (word_lt ..) _
  simp only [win, Program.exists_accepts, butterfly, Program.eval_allocate]
  refine and_congr_right fun h => ?_
  let f := contribution z b
  have lt (j : Nat) : f j < 2^23 := (Nat.mod_lt _ (by decide : 0 < q)).trans (by decide)
  have hn (j : Nat) (hj : j < 6) : (s j).length = 23 := by simp [h _ hj]
  have hv (j : Nat) (hj : j < 6) : value (s j) = f j := by rw [h _ hj, value_bits_lt _ _ (lt j)]
  have bound : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 < 2^26 := by
    have := lt 0; have := lt 1; have := lt 2; have := lt 3; have := lt 4; have := lt 5; omega
  have ht := Nat.mod_lt (z*word b 0 23) (by decide : 0 < q)
  simp only [butterflyWords, Program.eval_bind, Program.eval_pure,
    six_eval _ _ _ _ _ _ (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide))
      (hn 3 (by decide)) (hn 4 (by decide)) (hn 5 (by decide))]
  simp (disch := decide) only [hv]
  rw [fold_eval _ bound, contributions, plus_eval _ _ ha ht, minus_eval _ _ ha ht]
  exact and_iff_right (by simp)

end MldsaGkr.Rows.Parametric
