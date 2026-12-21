import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open Gates
variable {B : Type} [Inhabited B] [XorOp B]

def csa : Nat → List B → List B → List B → Program B (List B × List B)
  | 0, _, _, _ => pure ([],[])
  | n+1, a, b, c => do
    let x := a.headD default
    let y := b.headD default
    let z := c.headD default
    let bit ← andBit (x ^^^ z) (y ^^^ z)
    let (s,t) ← csa n a.tail b.tail c.tail
    return ((x ^^^ y ^^^ z) :: s, (bit ^^^ z) :: t)

def six (a b c d e f : List B) : Program B (List B) := do
  let (s,t) ← csa 23 a b c
  let (u,v) ← csa 23 d e f
  let (x,y) ← csa 24 s (default :: t) u
  let (r,w) ← csa 25 x (default :: y) (default :: v)
  return (← add 26 r (default :: w) default).1

theorem csa_eval (n : Nat) (a b c : List Bool)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.length ≤ n) :
    let r := (csa n a b c).eval
    r.1.length = n ∧ r.2.length = n ∧ value r.1 + 2*value r.2 = value a + value b + value c := by
  induction n generalizing a b c with
  | zero => simp only [Nat.le_zero, List.length_eq_zero_iff] at ha hb hc
            subst a; subst b; subst c; decide
  | succ n ih =>
    obtain ⟨sa,sb,h⟩ := ih a.tail b.tail c.tail (by simp; omega) (by simp; omega) (by simp; omega)
    have head (z : List Bool) : value z = (z.headD false).toNat + 2*value z.tail := by cases z <;> rfl
    have bit (x y z : Bool) :
        (x ^^^ y ^^^ z).toNat + 2 * (((x ^^^ z) &&& (y ^^^ z)) ^^^ z).toNat =
          x.toNat + y.toNat + z.toNat := by cases x <;> cases y <;> cases z <;> rfl
    have := bit (a.headD false) (b.headD false) (c.headD false)
    simp only [csa, Program.eval_bind, Program.eval_pure, eval_and, List.length_cons, sa, sb,
      value, show (default : Bool) = false by rfl]
    rw [head a, head b, head c]
    refine ⟨trivial, trivial, ?_⟩
    omega

theorem six_eval (a b c d e f : List Bool)
    (ha : a.length = 23) (hb : b.length = 23) (hc : c.length = 23)
    (hd : d.length = 23) (he : e.length = 23) (hf : f.length = 23) :
    (six a b c d e f).eval = bits (value a + value b + value c + value d + value e + value f) 26 := by
  have h₁ := csa_eval 23 a b c ha.le hb.le hc.le
  have h₂ := csa_eval 23 d e f hd.le he.le hf.le
  simp only [six, Program.eval_bind, Program.eval_pure, show (default : Bool) = false by rfl]
  generalize (csa 23 a b c).eval = i at *
  generalize (csa 23 d e f).eval = j at *
  have h₃ := csa_eval 24 i.1 (false :: i.2) j.1 (by omega) (by simp [h₁.2.1]) (by omega)
  generalize (csa 24 i.1 (false :: i.2) j.1).eval = k at *
  have h₄ := csa_eval 25 k.1 (false :: k.2) (false :: j.2) (by omega)
    (by simp [h₃.2.1]) (by simp [h₂.2.1])
  generalize (csa 25 k.1 (false :: k.2) (false :: j.2)).eval = l at *
  rw [Gates.eval_add _ _ _ _ (by omega) (by simp [h₄.2.1])]
  simp only [value, Bool.toNat_false] at h₃ h₄ ⊢
  exact congrArg (fun n => bits n 26) (by omega)

end MldsaGkr.Rows.Parametric
