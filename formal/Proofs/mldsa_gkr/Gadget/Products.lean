module

public import Gadget.Netlist.Booth
public import Gadget.Netlist.Ledger
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Gadget.Netlist.Products

-- The exported taps are in layer order. The adder certificates refer to absolute names.
def insertTap (prev : Ports) (i : Nat) : Form → Form
  | [] => [i]
  | j :: js => if prev.name i ≤ prev.name j then i :: j :: js else j :: insertTap prev i js

theorem insert_perm (prev : Ports) (i : Nat) (xs : Form) :
    (insertTap prev i xs).Perm (i :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons j js ih =>
    rw [insertTap]
    split
    · exact .refl _
    · exact (ih.cons j).trans (.swap _ _ _)

theorem sort_perm (prev : Ports) (xs : Form) :
    (xs.foldr (insertTap prev) []).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih => exact (insert_perm prev i _).trans (ih.cons i)

def orderedGate (prev : Ports) (g : Gate) : Gate :=
  let sort := fun xs : Form => xs.foldr (insertTap prev) []
  ⟨sort g.x, sort g.y, if g.select.isSome then g.z else sort g.z, g.select⟩

theorem parity_perm (v : Bits) {a b : Form} (h : List.Perm a b) : parity v a = parity v b := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (v i ^^ ·) ih
  | swap i j xs => simp only [parity, List.foldr_cons, Bool.xor_left_comm (v j) (v i)]
  | trans _ _ ih ij => exact ih.trans ij

theorem eval_ordered (prev : Ports) (p : Public) (v : Bits) (a : Gate) :
    (orderedGate prev a).eval p v = a.eval p v := by
  have eq := fun xs => parity_perm v (sort_perm prev xs)
  cases h : a.select <;> simp [orderedGate, Gate.eval, h, eq]

def ordered (prev : Ports) : List Layer → List Layer
  | [] => []
  | l :: ls => {l with gates := l.gates.map (orderedGate prev)} :: ordered (names l) ls

theorem run_ordered (p : Public) (v : Bits) (prev : Ports) (ls : List Layer) :
    runLayers p v (ordered prev ls) = runLayers p v ls := by
  induction ls generalizing prev v with
  | nil => rfl
  | cons l ls ih =>
    let sorted := {l with gates := l.gates.map (orderedGate prev)}
    change runLayers p (readBits (runLayer p v sorted)) (ordered (names l) ls) =
      runLayers p (readBits (runLayer p v l)) ls
    simp only [ih, sorted, runLayer, List.map_map, Function.comp_def, eval_ordered]

def canonical (c : Circuit) (n : Nat) : Circuit :=
  {c with layers := ordered (initialNames n) c.layers}

theorem eval_eq {c : Circuit} {g : Graph} {out : List Nat}
    (h : (canonical c g.inputs).check g out = true) (p : Public) (u : Bits) :
    c.eval p u = out.map (g.value p u) := by
  refine Eq.trans ?_ (Circuit.eval_eq h p u)
  exact congrArg (fun f => c.terminals.map f) (run_ordered p u (initialNames g.inputs) c.layers).symm

def dot {l : Nat} (A Z : Fin l → Word 23) := ∑ j, (A j).val * (Z j).val

def residual {l : Nat} (A Z : Fin l → Word 23) (C T Y : Word 23) (K : Word 26) : ℤ :=
  (dot A Z : ℤ) - (C.val * T.val : ℕ) - Y.val - ((K.val : ℤ) - q) * q

theorem residual44 (A Z : Fin 4 → Word 23) (C T Y : Word 23) (K : Word 26) :
    residual A Z C T Y K = Gadget.Pointwise.residual A Z C T Y K := rfl

theorem bounds {l : Nat} (hl : l ≤ 7) (A Z : Fin l → Word 23) (C T Y : Word 23) (K : Word 26) :
    |residual A Z C T Y K| < (2 : ℤ)^49 ∧
    q^2 + dot A Z + 2^13*K.val < 2^50 ∧
    C.val*T.val + Y.val + 2^23*K.val + K.val < 2^50 := by
  have w (a : Word 23) : a.val ≤ 8388607 := Nat.le_sub_one_of_lt a.isLt
  have d : dot A Z ≤ 7 * (8388607 * 8388607) := calc
    _ ≤ ∑ _ : Fin l, 8388607 * 8388607 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul (w _) (w _)
    _ = l * (8388607 * 8388607) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hl
  have ct := Nat.mul_le_mul (w C) (w T)
  have hy := w Y
  have hk := K.isLt
  rw [abs_lt]
  norm_num [residual, q] at *
  omega

def fromInputs (l : Nat) (u : Bits) : ℤ :=
  residual (l := l) (fun i => decode u (1+23*i.val) 23) (fun i => decode u (1+23*l+23*i.val) 23)
    (decode u (1+46*l) 23) (decode u (24+46*l) 23) (decode u (47+46*l) 23) (decode u (70+46*l) 26)

theorem no_wrap {l : Nat} (hl : l ≤ 7) (u : Bits) :
    |fromInputs l u| < (2 : ℤ)^(51-1 : Nat) :=
  lt_trans (bounds hl _ _ _ _ _ _).1 (by decide)


def checkedLayer (prev : Ports) (l : Layer) : Layer :=
  {l with gates := l.gates.map (orderedGate prev)}

theorem join {g : Graph} {prev : Ports} {l : Layer} {ls : List Layer}
    (h : layerChecks g prev (checkedLayer prev l) = true)
    (ht : wiring g (names l) (ordered (names l) ls) = true) :
    wiring g prev (ordered prev (l :: ls)) = true :=
  Bool.and_eq_true_iff.mpr ⟨h, ht⟩

theorem doneLayers {g : Graph} {prev : Ports} :
    wiring g prev (ordered prev []) = true := rfl

theorem wiringCheck {c : Circuit} {g : Graph} {out : List Nat}
    (h : wiring g (initialNames g.inputs) (ordered (initialNames g.inputs) c.layers) = true)
    (last : let ls := lastNames (initialNames g.inputs) (ordered (initialNames g.inputs) c.layers)
            c.terminals.all (· < ls.size) = true ∧ c.terminals.map ls.name = out) :
    (canonical c g.inputs).check g out = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h, last.1⟩, decide_eq_true last.2⟩

end Gadget.Netlist.Products
