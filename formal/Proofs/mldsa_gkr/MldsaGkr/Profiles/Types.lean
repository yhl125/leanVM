import MldsaGkr.Schedule

namespace MldsaGkr.Profiles

set_option genSizeOf false
set_option genInjectivity false

-- This tag needs only case analysis, without a compiled constructor index.
set_option genCtorIdx false in
inductive Variant where
  | dsa65
  | dsa87

structure Layout where
  bits : Nat
  words : Nat
  base : Nat
  live : Nat
  zeros : Nat
  productLogs : List Nat
  degree : Nat
  rowLog : Nat
  equations : Nat
  openings : Nat
  linearItems : Nat
  drawDim : Nat
  keccakLog : Nat
  familyLogs : List Nat
  butterfly : List Nat
  pointwise : List Nat

/-- Expected values independent of the Lean recomputation.
List sizes are paired with their successors. Each shape gives height and width.
The uses follow the budget's key order. -/
structure Row where
  levels : List Level
  lists : List (Nat × Nat)
  shapes : List (Nat × Nat)
  caps : List Nat
  ordered : List (Nat × Nat)
  joined : List Nat
  uses : List (Nat × Nat)
  count : Nat
  form : Nat
  proof : Nat
  record : Nat × Nat × Nat
  subtotal : Nat
  lift : Nat

structure Data where
  layout : Layout
  budget : List (String × Nat × Nat)
  units : Nat
  worst : Nat
  rows : List Row

end MldsaGkr.Profiles
