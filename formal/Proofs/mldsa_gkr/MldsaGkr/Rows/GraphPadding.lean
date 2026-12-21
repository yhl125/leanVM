import MldsaGkr.Rows.BinaryProduct
import MldsaGkr.Lattice.Graphs

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec Gadget.Netlist

def zeroTransform : Bits := fun i => decide (i = 0)

theorem zero_transform (s : Fin 1024) :
    (Butterfly.eval false s zeroTransform).all id = true := by
  apply (Butterfly.accepts_iff false s _ rfl).mpr
  constructor
  · change (((0 + (Butterfly.publicTwiddle false s).z.val * 0 : Nat) : Int) - 0 - 0 * Gadget.q = 0)
    simp
  · rfl

def zeroProduct (p : Params) (k : Fin (2^26)) : Bits :=
  fun i => if i = 0 then true else if 70+46*p.l ≤ i then k.val.testBit (i-(70+46*p.l)) else false

theorem zero_product (p : Params) (k : Fin (2^26)) :
    Products.fromInputs p.l (zeroProduct p k) = 0 ↔ k.val = q := by
  have terms (i : Fin p.l) : (decode (zeroProduct p k) (1+23*i.val) 23).val = 0 := by
    rw [decode_eq]
    have z : wires (zeroProduct p k) (1+23*i.val) 23 = bits 0 23 := by
      apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      simp [zeroProduct, show ¬70+46*p.l ≤ 1+23*i.val+j by omega]
    rw [z, value_bits]
    rfl
  have quotient : (decode (zeroProduct p k) (70+46*p.l) 26).val = k.val := by
    rw [decode_eq]
    have z : wires (zeroProduct p k) (70+46*p.l) 26 = bits k.val 26 := by
      apply List.map_congr_left
      intro j _
      simp [zeroProduct]
    rw [z, value_bits_lt _ _ k.isLt]
  have zero (a : Nat) (ha : a = 1 ∨ a = 47) : (decode (zeroProduct p k) (a+46*p.l) 23).val = 0 := by
    rw [decode_eq]
    have z : wires (zeroProduct p k) (a+46*p.l) 23 = bits 0 23 := by
      apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      simp [zeroProduct, show a ≠ 0 by omega, show ¬70+46*p.l ≤ a+46*p.l+j by omega]
    rw [z,value_bits]
    rfl
  simp [Products.fromInputs, Products.residual, Products.dot, terms, quotient, zero _ (.inl rfl),
    zero _ (.inr rfl), q, Gadget.q]
  omega

theorem product_fill (p : Params) (hp : Wide p) (k : Fin (2^26)) (eval : Bits → List Bool)
    (cert : ∀ u : Bits, u 0 = true → ((eval u).all id = true ↔ Products.fromInputs p.l u = 0)) :
    ((eval (zeroProduct p k)).all id = true ↔ k.val = q) ∧
    ((∃ aux, (binaryProduct p (zeroProduct p k)).accepts aux (fun _ => True)) ↔ k.val = q) := by
  rw [cert _ rfl, binaryProduct_iff p hp, zero_product p]
  exact ⟨Iff.rfl, Iff.rfl⟩

end MldsaGkr.Rows.Parametric
