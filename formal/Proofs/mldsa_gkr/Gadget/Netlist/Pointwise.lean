module

public import Gadget.Netlist.PointwiseWiring
public import Gadget.Netlist.PointwiseLedger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Gadget.Netlist.Pointwise

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem booth0 : productCheck graph 1 93 digits0 = true := by decide +kernel
theorem booth1 : productCheck graph 24 116 digits1 = true := by decide +kernel
theorem booth2 : productCheck graph 47 139 digits2 = true := by decide +kernel
theorem booth3 : productCheck graph 70 162 digits3 = true := by decide +kernel
theorem booth4 : productCheck graph 208 185 digits4 = true := by decide +kernel

def operandsA (u : Bits) (j : Fin 4) := decode u (1+23*j.val) 23
def operandsZ (u : Bits) (j : Fin 4) := decode u (93+23*j.val) 23
def residual (u : Bits) :=
  Gadget.Pointwise.residual (operandsA u) (operandsZ u) (decode u 185 23) (decode u 208 23)
    (decode u 231 23) (decode u 254 26)

private theorem pw_total (u : Bits) (one : graph.value publicBits u 0 = true) :
    total (graph.value publicBits u) pwSpec = residual u - 1 := by
  simp only [pwSpec, factors, List.flatten_cons, List.flatten_nil, List.append_nil, total_append, word_total,
    product_total publicBits u one false booth0 (by decide) (by decide),
    product_total publicBits u one false booth1 (by decide) (by decide),
    product_total publicBits u one false booth2 (by decide) (by decide),
    product_total publicBits u one false booth3 (by decide) (by decide),
    product_total publicBits u one true booth4 (by decide) (by decide),
    input_value (g := graph) publicBits u (s := 231) (n := 23) (by decide),
    input_value (g := graph) publicBits u (s := 254) (n := 26) (by decide)]
  simp [total, value, parity, one, residual, Gadget.Pointwise.residual, Gadget.Pointwise.products,
    operandsA, operandsZ, Fin.sum_univ_four, Nat.cast_add, Nat.cast_mul]
  ring

theorem accepts_iff (u : Bits) (hu : u 0 = true) : (eval u).all id = true ↔ residual u = 0 := by
  have one : graph.value publicBits u 0 = true := by rw [Graph.value, ite_eq_left (by decide), hu]
  have h := ZeroCert.exact_zero_of (X := residual u) pw_shape pw_adders publicBits u one (pw_balance _ one)
    (by rw [pw_total u one]; apply offset_mod) (Gadget.Pointwise.no_wrap ..)
  rw [eval, Circuit.eval_eq wiring_checked, List.all_map, Function.id_comp]
  exact h

end Gadget.Netlist.Pointwise
