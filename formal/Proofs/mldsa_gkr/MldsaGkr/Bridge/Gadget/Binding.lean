module

public import MldsaGkr.Bridge.Gadget.Layout

@[expose] public section
namespace MldsaGkr.Bridge.Gadget
open MldsaGkr.Lattice _root_.Gadget.Netlist

theorem bf_binds {P : Nat} (i : Fin P) (rows : Fin 3 × Nat → Bits)
    (W : Fin 13 → Trace) (k' ep em : Fin 13 → Aux)
    (ports : ∀ p h j, BFPorts (rows (bfInstance i p h j)) (W p) (k' p) (ep p) (em p) h j)
    (accept : ∀ p h j, (Butterfly.eval false (slot h j) (rows (bfInstance i p h j))).all id = true) :
    ∀ p, Residuals (W p) (k' p) (ep p) (em p) := by
  intro p h j
  obtain ⟨one, a, b, ap, bp, k, plus, minus⟩ := ports p h j
  obtain ⟨m, t⟩ := (Butterfly.accepts_iff false (slot h j) _ one).mp (accept p h j)
  simp only [Butterfly.mResidual, _root_.Gadget.M.residual, Nat.cast_add, Nat.cast_mul,
    a, b, ap, k] at m
  simp only [Butterfly.tResidual, _root_.Gadget.T.residual, a, ap, bp, plus, minus] at t
  rw [add_comm (W p h.castSucc (address h j false))] at m
  have hz : ((Butterfly.publicTwiddle false (slot h j)).z.val : ℤ) = twiddle h j := by
    unfold twiddle slot
    congr 1
  rw [hz] at m
  dsimp only
  simpa only [MLDSA.Spec.q, _root_.Gadget.q] using And.intro m t

theorem pw_binds {P : Nat} (i : Fin P) (rows : Nat → Bits)
    (W : Fin 13 → Trace) (AcceptedOutput : Fin 4096 → ℤ) (K : Fin 1024 → ℤ)
    (ports : ∀ r f, PWPorts (rows (pwInstance i r f)) W AcceptedOutput K r f)
    (accept : ∀ r f, (Pointwise.eval (rows (pwInstance i r f))).all id = true) :
    MldsaGkr.Lattice.Pointwise W AcceptedOutput K := by
  intro r f
  obtain ⟨one, a, z, c, t, y, k⟩ := ports r f
  have h := (Pointwise.accepts_iff _ one).mp (accept r f)
  simpa only [Pointwise.residual, _root_.Gadget.Pointwise.residual, _root_.Gadget.Pointwise.products,
    Nat.cast_sum, Nat.cast_mul, a, z, c, t, y, k, MLDSA.Spec.q, _root_.Gadget.q] using h

end MldsaGkr.Bridge.Gadget
