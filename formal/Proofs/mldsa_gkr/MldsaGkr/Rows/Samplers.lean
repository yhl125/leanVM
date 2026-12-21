import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec Gates
variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def done (tau : Nat) (xs : List B) : Program B B := do
  let d := fun i => if tau.testBit i then xs[i]! else ~~~xs[i]!
  andBit (← andBit (← andBit (d 0) (d 1)) (← andBit (d 2) (d 5))) (← andBit (d 3) (d 4))

def challengeWords (tau : Nat) (y rank : List B) : Program B (Outputs B) := do
  let (u, _) ← add 8 rank (constant (256-tau) 8) default
  let (_, le) ← sub 8 u y
  let eff ← andBit le (~~~(← done tau rank))
  let (nxt, _) ← add 6 rank [eff] default
  return ([], [("y",y),("n",rank),("eff",[eff]),("nxt",nxt)])

def challenge (p : Params) (col : Nat → B) : Circuit B :=
  (challengeWords p.τ (wires col 0 8) (wires col 8 6)).allocate
    (if p.τ = 49 then 0xffffffe else 0xffffff8)

def rankWidth (p : Params) := if p.τ = 49 then 27 else 25

def eligible (p : Params) (n y : Nat) := decide (n < p.τ ∧ y ≤ 256-p.τ+n)

theorem done_bit (p : Params) (hp : Wide p) : ∀ n : Fin 64,
    (done p.τ (bits n.val 6)).eval = decide (n.val = p.τ) := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem challenge_ports (p : Params) (hp : Wide p) (col : Nat → Bool)
    (ok : (challenge p col).accepts (wires col 14 (rankWidth p)) (fun _ => True))
    (bound : word col 8 6 ≤ p.τ) :
    let n := word col 8 6
    let hit := eligible p n (word col 0 8)
    let ps := ((challenge p col).read col 14).2
    port "eff" ps = [hit] ∧ port "nxt" ps = bits (n + hit.toNat) 6 ∧
      n + hit.toNat ≤ p.τ ∧ n + hit.toNat < 64 := by
  have ht : 0 < p.τ ∧ p.τ < 64 := by rcases hp with rfl | rfl <;> decide
  have hy := word_lt col 0 8
  have hn := word_lt col 8 6
  have flag (n y : Nat) (h : n ≤ p.τ) :
      (decide (y ≤ (n + (256-p.τ) % 256) % 256) &&& ~~~(decide (n = p.τ))) = eligible p n y := by
    rw [and_bool, not_bool, eligible]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  dsimp only
  rw [(assigned ok).2]
  simp only [challenge, Program.eval_allocate, challengeWords, word_bits, Program.eval_bind,
    Program.eval_pure, eval_and, constant_bits, done_bit p hp ⟨_,hn⟩]
  simp (disch := simp) only [Gates.eval_sub, Gates.eval_add, value_bits, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hn,
    value, Nat.mul_zero, Nat.add_zero]
  have effect := flag _ (word col 0 8) bound
  simp only [show (default : Bool) = false by rfl, Bool.toNat_false, Nat.add_zero, Nat.reducePow]
  rw [effect]
  refine ⟨rfl, rfl, ?_⟩
  by_cases hit : word col 8 6 < p.τ ∧ word col 0 8 ≤ 256 - p.τ + word col 8 6 <;>
    simp [eligible, hit] <;> omega

theorem matrix_ports (col : Nat → Bool)
    (ok : (MatrixAccept col).accepts (wires col 32 33) (fun _ => True)) :
    let v := word col 0 23
    let o := word col 23 9
    let ps := ((MatrixAccept col).read col 32).2
    port "em" ps = [decide (v < q ∧ o < 256)] ∧
    port "nxt" ps = bits (o + (decide (v < q)).toNat) 9 := by
  have hv := word_lt col 0 23
  have ho := word_lt col 23 9
  have high : (bits (word col 23 9) 9)[8]! = decide (256 ≤ word col 23 9) := by
    simp [bits, Nat.testBit_eq_decide_div_mod_eq, getElem!_pos]
    omega
  dsimp only
  rw [(assigned ok).2]
  delta MatrixAccept xa
  simp only [Program.eval_allocate, word_bits, Program.eval_bind,
    Program.eval_pure, constant_bits, eval_and, high]
  simp (disch := simp) only [Gates.eval_sub, Gates.eval_add, value_append, bits_length, value_bits,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt ho, value, Nat.mul_zero, Nat.add_zero]
  change [(!(decide (8380417 ≤ word col 0 23)) && !(decide (256 ≤ word col 23 9)))] = _ ∧
    bits (word col 23 9 + (!(decide (8380417 ≤ word col 0 23))).toNat) 9 = _
  by_cases small : word col 0 23 < 8380417 <;> by_cases emit : word col 23 9 < 256 <;>
    simp [q, Nat.le_of_not_gt, Nat.not_le.mpr, *]

theorem matrix_counts (rows : Nat → Nat → Bool)
    (ok : ∀ i < 512, (MatrixAccept (rows i)).accepts (wires (rows i) 32 33) (fun _ => True))
    (seed : wires (rows 0) 23 9 = bits 0 9)
    (link : ∀ i < 511, wires (rows (i+1)) 23 9 = port "nxt" ((MatrixAccept (rows i)).read (rows i) 32).2)
    (fill : ∀ i, 336 ≤ i → i < 512 → word (rows i) 0 23 = q) :
    (∀ i < 512, word (rows i) 23 9 ≤ min i 336) ∧
    (∀ i < 511, word (rows (i+1)) 23 9 =
      word (rows i) 23 9 + (decide (word (rows i) 0 23 < q)).toNat) := by
  have step (i : Nat) (hi : i < 511) := copied ((link i hi).trans (matrix_ports _ (ok i (by omega))).2)
  have b (i : Nat) (hi : i < 512) : word (rows i) 23 9 ≤ min i 336 := by
    induction i with
    | zero => rw [copied seed]; decide
    | succ i ih =>
      specialize ih (by omega)
      rw [step i (by omega)]
      by_cases h : i < 336
      · have := Bool.toNat_le (decide (word (rows i) 0 23 < q))
        omega
      · simp only [fill i (by omega) (by omega), lt_self_iff_false, decide_false, Bool.toNat_false]
        omega
  refine ⟨b, fun i hi => (step i hi).trans (Nat.mod_eq_of_lt ?_)⟩
  have := Bool.toNat_le (decide (word (rows i) 0 23 < q))
  have := b i (by omega)
  omega

theorem challenge_counts (p : Params) (hp : Wide p) (rows : Nat → Nat → Bool)
    (ok : ∀ i < 264, (challenge p (rows i)).accepts (wires (rows i) 14 (rankWidth p)) (fun _ => True))
    (seed : wires (rows 0) 8 6 = bits 0 6)
    (link : ∀ i < 263, wires (rows (i+1)) 8 6 = port "nxt" ((challenge p (rows i)).read (rows i) 14).2) :
    ∀ i < 264, word (rows i) 8 6 ≤ p.τ ∧
      value (port "nxt" ((challenge p (rows i)).read (rows i) 14).2) =
      word (rows i) 8 6 + (eligible p (word (rows i) 8 6) (word (rows i) 0 8)).toNat := by
  have b (i : Nat) (hi : i < 264) : word (rows i) 8 6 ≤ p.τ := by
    induction i with
    | zero => rw [copied seed]; exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨_,nxt,b,lt⟩ := challenge_ports p hp _ (ok i (by omega)) (ih (by omega))
      rw [copied ((link i (by omega)).trans nxt), Nat.mod_eq_of_lt (show _ < 2^6 from lt)]
      exact b
  intro i hi
  obtain ⟨_,nxt,_,lt⟩ := challenge_ports p hp _ (ok i hi) (b i hi)
  exact ⟨b i hi, by rw [nxt, value_bits_lt _ _ lt]⟩

end MldsaGkr.Rows.Parametric
