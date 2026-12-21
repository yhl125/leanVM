module

public import MldsaGkr.Lattice.Params
public import Gadget.Netlist.Butterfly
public import Gadget.Netlist.PointwiseData65
public import Gadget.Netlist.PointwiseData87

@[expose] public section
namespace MldsaGkr.Lattice.Parametric
open MLDSA.Spec Gadget.Netlist

def slot (h : Fin 8) (j : Fin 128) : Fin 1024 := ⟨128 * h.val + j.val, by omega⟩

def family (p : Params) (m : Member p) : Fin 3 × Nat :=
  if m.val < p.l then (0, m.val)
  else if m.val < p.l+p.k then (1, m.val-p.l)
  else if m.val < p.l+2*p.k then (0, m.val-p.k)
  else (2, 0)

theorem members (p : Params) (j : Fin p.l) (r : Fin p.k) :
    family p (z p j) = (0, j.val) ∧ family p (t p r) = (0, p.l + r.val) ∧
    family p (w p r) = (1, r.val) ∧ family p (c p) = (2, 0) := by
  simp [family, z, t, w, c, j.isLt, r.isLt, show p.l + p.k + r.val < p.l + 2*p.k by omega,
    show p.l + p.k + r.val - p.k = p.l+r.val by omega]
  omega

theorem families (p : Params) (a : Fin 3) (i : Nat) :
    (∃ m, family p m = (a,i)) ↔
      (a = 0 ∧ i < p.l+p.k) ∨ (a = 1 ∧ i < p.k) ∨ (a = 2 ∧ i = 0) := by
  constructor
  · rintro ⟨m,h⟩
    unfold family at h
    split_ifs at h <;> cases h <;> omega
  · rintro (⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl,rfl⟩)
    · by_cases hz : i < p.l
      · exact ⟨z p ⟨i,hz⟩, by simp [family,z,hz]⟩
      · refine ⟨⟨p.k+i, by omega⟩, ?_⟩
        simp only [family]
        split_ifs <;> simp_all <;> omega
    · refine ⟨w p ⟨i,hi⟩, ?_⟩
      simp [w, family, hi]
    · refine ⟨c p, ?_⟩
      simp [c, family]; omega

def butterflyPorts (u : Bits) (W : Trace) (k' ep em : Aux) (h : Fin 8) (j : Fin 128) : Prop :=
  u 0 = true ∧
  ((decode u 1 23).val : ℤ) = W h.castSucc (address h j false) ∧
  ((decode u 24 23).val : ℤ) = W h.castSucc (address h j true) ∧
  ((decode u 47 23).val : ℤ) = W h.succ (address h j false) ∧
  ((decode u 70 23).val : ℤ) = W h.succ (address h j true) ∧
  ((decode u 93 24).val : ℤ) = k' h j ∧
  ((u 117).toNat : ℤ) = ep h j ∧ ((u 118).toNat : ℤ) = em h j

theorem forward (rows : Fin 8 → Fin 128 → Bits) (W : Trace) (k' ep em : Aux)
    (bind : ∀ h j, butterflyPorts (rows h j) W k' ep em h j)
    (accept : ∀ h j, (Butterfly.eval false (slot h j) (rows h j)).all id = true) :
    Residuals W k' ep em ∧ (∀ h j, 0 ≤ k' h j ∧ k' h j < 2^24 ∧
      (ep h j = 0 ∨ ep h j = 1) ∧ (em h j = 0 ∨ em h j = 1)) ∧
    ∀ f, (W 8 f : Zq) = evalAt (fun i => (W 0 i : Zq)) f := by
  have eq : Residuals W k' ep em := by
    intro h j
    obtain ⟨one, a, b, ap, bp, k, plus, minus⟩ := bind h j
    obtain ⟨m, t⟩ := (Butterfly.accepts_iff false (slot h j) _ one).mp (accept h j)
    simp only [Butterfly.mResidual, Gadget.M.residual, Nat.cast_add, Nat.cast_mul, a, b, ap, k] at m
    simp only [Butterfly.tResidual, Gadget.T.residual, a, ap, bp, plus, minus] at t
    rw [add_comm (W h.castSucc (address h j false))] at m
    have hz : ((Butterfly.publicTwiddle false (slot h j)).z.val : ℤ) = twiddle h j := by
      unfold twiddle slot
      congr 1
    rw [hz] at m
    dsimp only
    simpa only [q, Gadget.q] using And.intro m t
  refine ⟨eq, ?_, forward_network W k' ep em eq⟩
  intro h j
  obtain ⟨_, _, _, _, _, k, plus, minus⟩ := bind h j
  rw [← k, ← plus, ← minus]
  have hk := (decode (rows h j) 93 24).isLt
  have flag (b : Bool) : (b.toNat : ℤ) = 0 ∨ (b.toNat : ℤ) = 1 := by cases b <;> decide
  exact ⟨by omega, by omega, flag _, flag _⟩

def productPorts (p : Params) (u : Bits) (W : Member p → Trace) (A : Cells p → ℤ)
    (K : Rows p → ℤ) (r : Fin p.k) (f : Fin 256) : Prop :=
  u 0 = true ∧
  (∀ j, ((decode u (1+23*j.val) 23).val : ℤ) = A (cell p r j f)) ∧
  (∀ j, ((decode u (1+23*p.l+23*j.val) 23).val : ℤ) = W (z p j) 8 f) ∧
  ((decode u (1+46*p.l) 23).val : ℤ) = W (c p) 8 f ∧
  ((decode u (24+46*p.l) 23).val : ℤ) = W (t p r) 8 f ∧
  ((decode u (47+46*p.l) 23).val : ℤ) = W (w p r) 8 f ∧
  ((decode u (70+46*p.l) 26).val : ℤ) = K (row p r f)

theorem products (p : Params) (eval : Bits → List Bool)
    (checked : ∀ u, u 0 = true → ((eval u).all id = true ↔ Products.fromInputs p.l u = 0))
    (rows : Fin p.k → Fin 256 → Bits) (W : Member p → Trace) (A : Cells p → ℤ) (K : Rows p → ℤ)
    (bind : ∀ r f, productPorts p (rows r f) W A K r f)
    (accept : ∀ r f, (eval (rows r f)).all id = true) :
    Pointwise p W A K ∧ ∀ r f, 0 ≤ K (row p r f) ∧ K (row p r f) < 2^26 := by
  constructor
  · intro r f
    obtain ⟨one, a, z, c, t, y, k⟩ := bind r f
    have h := (checked _ one).mp (accept r f)
    simpa only [Products.fromInputs, Products.residual, Products.dot,
      Nat.cast_sum, Nat.cast_mul, a, z, c, t, y, k, q, Gadget.q] using h
  · intro r f
    obtain ⟨_, _, _, _, _, _, k⟩ := bind r f
    rw [← k]
    have hk := (decode (rows r f) (70+46*p.l) 26).isLt
    omega

theorem products65 : type_of% (products p65 Pointwise65.eval Pointwise65.accepts_iff) :=
  products p65 Pointwise65.eval Pointwise65.accepts_iff

theorem products87 : type_of% (products p87 Pointwise87.eval Pointwise87.accepts_iff) :=
  products p87 Pointwise87.eval Pointwise87.accepts_iff

end MldsaGkr.Lattice.Parametric
