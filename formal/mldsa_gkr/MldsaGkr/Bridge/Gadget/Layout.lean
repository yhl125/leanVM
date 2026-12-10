module

public import MldsaGkr.Lattice.Core
public import Gadget.Netlist.Butterfly
public import Gadget.Netlist.Pointwise

@[expose] public section
namespace MldsaGkr.Bridge.Gadget
open MldsaGkr.Lattice _root_.Gadget.Netlist

def slot (h : Fin 8) (j : Fin 128) : Fin 1024 := ⟨128 * h.val + j.val, by lia⟩

/-- Family and family-local member in EightButterflies, FourButterflies, SingleButterfly order. -/
def familyMember (p : Fin 13) : Fin 3 × Nat :=
  if p.val < 4 then (0, p.val)
  else if p.val < 8 then (1, p.val - 4)
  else if p.val < 12 then (0, p.val - 4)
  else (2, 0)

def bfInstance {P : Nat} (i : Fin P) (p : Fin 13) (h : Fin 8) (j : Fin 128) : Fin 3 × Nat :=
  let (family, t) := familyMember p
  (family, i.val + P * ((slot h j).val + 1024 * t))

def pwInstance {P : Nat} (i : Fin P) (r : Fin 4) (f : Fin 256) : Nat :=
  i.val + P * (rowAddr r f).val

/-- public one, four stage words and three auxiliary ports, in physical order. -/
def BFPorts (u : Bits) (W : Trace) (k' ep em : Aux) (h : Fin 8) (j : Fin 128) : Prop :=
  u 0 = true ∧
  ((decode u 1 23).val : ℤ) = W h.castSucc (address h j false) ∧
  ((decode u 24 23).val : ℤ) = W h.castSucc (address h j true) ∧
  ((decode u 47 23).val : ℤ) = W h.succ (address h j false) ∧
  ((decode u 70 23).val : ℤ) = W h.succ (address h j true) ∧
  ((decode u 93 24).val : ℤ) = k' h j ∧
  ((u 117).toNat : ℤ) = ep h j ∧ ((u 118).toNat : ℤ) = em h j

def PWPorts (u : Bits) (W : Fin 13 → Trace) (AcceptedOutput : Fin 4096 → ℤ) (K : Fin 1024 → ℤ)
    (r : Fin 4) (f : Fin 256) : Prop :=
  u 0 = true ∧
  (∀ j, ((Pointwise.operandsA u j).val : ℤ) = AcceptedOutput (matrixAddr r j f)) ∧
  (∀ j, ((Pointwise.operandsZ u j).val : ℤ) = W (zMember j) 8 f) ∧
  ((decode u 185 23).val : ℤ) = W 12 8 f ∧
  ((decode u 208 23).val : ℤ) = W (tMember r) 8 f ∧
  ((decode u 231 23).val : ℤ) = W (wMember r) 8 f ∧
  ((decode u 254 26).val : ℤ) = K (rowAddr r f)

end MldsaGkr.Bridge.Gadget
