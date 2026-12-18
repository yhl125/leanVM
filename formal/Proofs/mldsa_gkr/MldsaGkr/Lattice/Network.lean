module

public import Gadget.Netlist.PublicTables
public import MLDSA.Spec.Sampling
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace MldsaGkr.Lattice
open MLDSA.Spec

/-- Distance between the two words in stage h. -/
def half (h : Fin 8) : Nat := 2 ^ (7 - h.val)

/-- Insert the side bit in ordinal j at bit 7 − h (PointwiseOutput). -/
def address (h : Fin 8) (j : Fin 128) (high : Bool) : Fin 256 :=
  ⟨2 * half h * (j.val / half h) + (if high then half h else 0) + j.val % half h,
   by revert h j high; decide +kernel⟩

/-- The same forward slot that parameterizes integer residual. -/
def twiddle (h : Fin 8) (j : Fin 128) : ℤ :=
  (Gadget.Netlist.Butterfly.publicTwiddle false ⟨128 * h.val + j.val, by lia⟩).z.val

def root (f : Fin 256) : Zq := (1753 : Zq) ^ (2 * BitRev8 f.val + 1)

/-- Direct evaluation at the root used by FIPS 204 Algorithm 41 for this frequency. -/
def evalAt (a : Fin 256 → Zq) (f : Fin 256) : Zq :=
  ∑ t : Fin 256, a t * root f ^ t.val

end MldsaGkr.Lattice
