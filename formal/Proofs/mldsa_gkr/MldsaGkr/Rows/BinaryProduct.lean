import MldsaGkr.Rows.Multiplier
import Gadget.Products
import MldsaGkr.Lattice.Network

namespace MldsaGkr.Rows.Parametric
open Gates MLDSA.Spec Finset
open Gadget.Netlist (decode)
variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def accumulate (A Z : Nat → List B) : Nat → Program B (List B)
  | 0 => pure (constant (q^2) 50)
  | n+1 => do
    let u ← accumulate A Z n
    let v ← product (A n) (Z n)
    return (← add 50 u v default).1

def pointWords (l : Nat) (A Z : Nat → List B) (C T Y K : List B) : Program B (Outputs B) := do
  let acc ← accumulate A Z l
  let (lhs, _) ← add 50 acc (List.replicate 13 default ++ K) default
  let ct ← product C T
  let (u, _) ← add 50 ct Y default
  let (v, _) ← add 50 u (List.replicate 23 default ++ K) default
  let (rhs, _) ← add 50 v K default
  return (lhs.zipWith (· ^^^ ·) rhs, [("A",(List.range l).flatMap A), ("Z",(List.range l).flatMap Z),
    ("C",C), ("T",T), ("Y",Y), ("K",K)])

def binaryProductMask (p : Params) := if p.l = 5 then
  0x3ffffffffffffffffffe000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000001ffffffffffffffe000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007fffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007fffff
  else
  0x3ffffffffffffffffffe000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000001ffffffffffffffe000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007fffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000007fffff

-- Use the graph's one-based port addresses. Column zero is the public one.
def binaryProduct (p : Params) (u : Nat → B) : Circuit B :=
  (pointWords p.l (fun i => wires u (1+23*i) 23) (fun i => wires u (1+23*p.l+23*i) 23)
    (wires u (1+46*p.l) 23) (wires u (24+46*p.l) 23) (wires u (47+46*p.l) 23)
    (wires u (70+46*p.l) 26)).allocate (binaryProductMask p)

theorem decode_eq (u : Nat → Bool) (s n : Nat) :
    (decode u s n).val = value (wires u s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have he : wires u s (n+1) = u s :: wires u (s+1) n := by
      simp only [wires, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 2; funext i; dsimp; congr 1; omega
    rw [he, value]
    change Nat.bit (Gadget.Netlist.parity u [s]) (decode u (s+1) n).val = _
    rw [ih]
    cases h : u s <;> simp [Gadget.Netlist.parity, h, Nat.bit]; omega

theorem accumulate_eval (A Z : Nat → List Bool)
    (ha : ∀ i, (A i).length = 23) (hz : ∀ i, (Z i).length = 23) (l : Nat) (hl : l ≤ 7) :
    (accumulate A Z l).eval.length = 50 ∧
    value (accumulate A Z l).eval = q^2 + ∑ i ∈ range l, value (A i) * value (Z i) := by
  induction l with
  | zero => simp [accumulate, value_bits_lt _ _ (by decide : q^2 < 2^50)]
  | succ l ih =>
    obtain ⟨sz, eq⟩ := ih (by omega)
    obtain ⟨ps, pv⟩ := product_eval _ _ (ha l) (hz l)
    have bound : (∑ i ∈ range (l+1), value (A i) * value (Z i)) ≤ 7 * (8388607 * 8388607) := calc
      _ ≤ ∑ _i ∈ range (l+1), 8388607 * 8388607 := by
        apply sum_le_sum
        intro i _
        have x := value_lt (A i)
        have y := value_lt (Z i)
        rw [ha] at x
        rw [hz] at y
        exact Nat.mul_le_mul (by omega) (by omega)
      _ = (l+1) * (8388607 * 8388607) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hl
    simp only [accumulate, Program.eval_bind, Program.eval_pure]
    rw [Gates.eval_add 50 _ _ _ sz.le (by omega)]
    simp only [eq, pv, bits_length, value_bits, show (default : Bool) = false by rfl, Bool.toNat_false,
      Nat.add_zero, true_and, sum_range_succ, ← Nat.add_assoc]
    rw [sum_range_succ] at bound
    exact Nat.mod_eq_of_lt (by unfold q; omega)

theorem binaryProduct_iff (p : Params) (hp : Wide p) (u : Nat → Bool) :
    (∃ aux, (binaryProduct p u).accepts aux (fun _ => True)) ↔ Gadget.Netlist.Products.fromInputs p.l u = 0 := by
  have hl : p.l ≤ 7 := by rcases hp with rfl | rfl <;> decide
  let A := fun i => wires u (1+23*i) 23
  let Z := fun i => wires u (1+23*p.l+23*i) 23
  let C := wires u (1+46*p.l) 23
  let T := wires u (24+46*p.l) 23
  let Y := wires u (47+46*p.l) 23
  let K := wires u (70+46*p.l) 26
  have wy : Y.length = 23 := by simp [Y,wires]
  have wk : K.length = 26 := by simp [K,wires]
  obtain ⟨sa, va⟩ := accumulate_eval A Z (by simp [A,wires]) (by simp [Z,wires]) p.l hl
  obtain ⟨sc, vc⟩ := product_eval C T (by simp [C,wires]) (by simp [T,wires])
  have bounds := (Gadget.Netlist.Products.bounds hl (fun i => decode u (1+23*i.val) 23)
    (fun i => decode u (1+23*p.l+23*i.val) 23) (decode u (1+46*p.l) 23)
    (decode u (24+46*p.l) 23) (decode u (47+46*p.l) 23) (decode u (70+46*p.l) 26)).2
  rw [Program.exists_accepts, and_true]
  change (∀ b ∈ ((pointWords p.l A Z C T Y K).allocate _).eval.1, b = false) ↔ _
  simp only [Program.eval_allocate, pointWords, Program.eval_bind, Program.eval_pure]
  simp (disch := simp [sa, sc, wk, wy]) only [Gates.eval_add, value_append, List.length_replicate,
    value_zeros, Nat.zero_add, va, vc, show (default : Bool) = false by rfl, Bool.toNat_false, Nat.add_zero]
  rw [all_xor_zero _ _ (by simp)]
  have sum (n : Nat) : Gadget.Netlist.Products.dot (l := n) (fun i => decode u (1+23*i.val) 23)
      (fun i => decode u (1+23*p.l+23*i.val) 23) = ∑ i ∈ range n, value (A i) * value (Z i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Gadget.Netlist.Products.dot, decode_eq, A, Z]
  simp only [Gadget.Netlist.Products.fromInputs, Gadget.Netlist.Products.residual, sum,
    decode_eq, value_bits, q, Gadget.q] at bounds ⊢
  dsimp only [C,T,Y,K]
  omega

theorem binaryProduct65 : type_of% (binaryProduct_iff p65 wide65) := binaryProduct_iff p65 wide65
theorem binaryProduct87 : type_of% (binaryProduct_iff p87 wide87) := binaryProduct_iff p87 wide87

end MldsaGkr.Rows.Parametric
