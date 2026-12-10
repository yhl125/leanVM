import MldsaGkr.Bridge.StageZero.Boundary

namespace MldsaGkr.Bridge.PhysicalGadgets
open StageZero MldsaGkr.Rows

/-- Native Response.zc column indices after cancellation in the affine forms. -/
def zdTaps (b : Nat) : List Nat :=
  if b = 0 then (List.range 23).map (40 + ·)
  else [1] ++ (if 2 ≤ b ∧ b < 18 then [b] else []) ++
    ((List.range (b-2)).map (18 + ·)) ++ [62+b]

def zdAffine (col : Nat → Bool) (b : Nat) : Bool :=
  (zdTaps b).foldl (fun v c => v ^^ col c) (0x1e000.testBit b)

-- Interpret the two Boolean expressions in the two-element ring to normalize
-- the unallocated constant gates as well as the XORs in each affine form.
namespace Affine

def z (b : Bool) : ZMod 2 := if b then 1 else 0
theorem inj {x y : Bool} (h : z x = z y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction
theorem beqZ (x y : Bool) : z (x.beq y) = 1 + z x + z y := by revert x y; decide
theorem notZ (x : Bool) : z (!x) = 1 + z x := by revert x; decide
theorem andZ (x y : Bool) : z (x && y) = z x * z y := by revert x y; decide

end Affine

open Affine

attribute [local cbv_opaque] Bool.and Bool.not Bool.beq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem zd_list (col : Nat → Bool) : (List.range 23).map (zdAffine col) = zc col := by
  cbv
  simp only [List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals
    apply inj
    simp only [beqZ, notZ, andZ, show z true = 1 from rfl, show z false = 0 from rfl, Nat.zero_add]
    grind

theorem zd_affine_eq (col : Nat → Bool) (b : Fin 23) :
    zdAffine col b.val = (zc col)[b.val]! := by
  rw [← zd_list]
  simp [getElem!_pos, b.isLt]

end MldsaGkr.Bridge.PhysicalGadgets
