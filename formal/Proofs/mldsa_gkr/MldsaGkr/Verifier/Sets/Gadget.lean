import MldsaGkr.Verifier.Sets.Front

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Parameters LeanVM.Protocol.Compile

-- The shared fold branches only on pointwise versus butterfly. The local
-- dimensions here include the dummy members of the three padded groups.
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false in
inductive Kind | sixteen | eight | single | pointwise

def Kind.family : Kind → Family
  | .sixteen | .eight | .single => .eightButterflies
  | .pointwise => .pw

def Kind.extra : Kind → Nat
  | .sixteen => 4 | .eight => 3 | .single => 0 | .pointwise => 1

def Kind.layers (v : Variant) : Kind → List (List (List Nat × List Nat × List Nat))
  | .pointwise => Data.pointwise v
  | _ => Data.butterfly

def Kind.inputs (v : Variant) : Kind → Nat
  | .pointwise => Data.pointwiseInputs v
  | _ => Data.butterflyInputs

def families : List Kind := [.sixteen,.eight,.single,.pointwise]

def gadgetFrag (v : Variant) (p : Nat) (f : Kind) :=
  gadgetWith p f.family (f.layers v) (f.inputs v) f.extra

def familyOps (v : Variant) (p : Nat) (f : Kind) :=
  gadgetOps p f.family (f.layers v) f.extra

theorem gadgetFit (v : Variant) (p : Nat) (hp : 4 ≤ p) (f : Kind) :
    Fits (fun _ => True) (familyOps v p f) (gadgetFrag v p f) :=
  gadgetWithFit p hp _ _ _ _

set_option maxRecDepth 100000 in
theorem layer_widths (v : Variant) :
    families.map (fun f => 10 + f.extra) = (Profiles.layout v).familyLogs ∧
    Data.butterfly.map List.length = (Profiles.layout v).butterfly ∧
    (Data.pointwise v).map List.length = (Profiles.layout v).pointwise := by
  cases v <;> decide +kernel

end MldsaGkr.Verifier.Sets
