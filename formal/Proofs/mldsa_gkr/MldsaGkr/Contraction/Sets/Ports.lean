import MldsaGkr.Contraction.Sets.Basis

namespace MldsaGkr.Contraction.Sets

/-- The inputs and gate arrays of gadgetWith, in increasing depth order. -/
def layers (l : Lane) (pw : Bool) : List (List Gate) :=
  match l with
  | .ml44 => if pw then Verifier.Data.pointwise else Verifier.Data.butterfly
  | .wide v => if pw then Verifier.Sets.Kind.pointwise.layers v
               else Verifier.Sets.Kind.single.layers v

def inputs (l : Lane) (pw : Bool) : Nat :=
  match l with
  | .ml44 => if pw then Verifier.Data.pointwiseInputs else Verifier.Data.butterflyInputs
  | .wide v => if pw then Verifier.Sets.Kind.pointwise.inputs v
               else Verifier.Sets.Kind.single.inputs v

def gates (l : Lane) (m : MapId) := (layers l m.pw).getD (m.depth-1) []

def width (l : Lane) (m : MapId) :=
  if m.depth == 1 then inputs l m.pw else ((layers l m.pw).getD (m.depth-2) []).length

def rightWidth (l : Lane) (m : MapId) :=
  if m.depth == 1 then 0 else if m.selector then 227 else width l m

def familyMaps (l : Lane) (pw : Bool) : List MapId :=
  ((List.range' 1 (layers l pw).length).filter fun d => pw || d != 4).map (⟨pw, ·⟩)

def publicMaps (l : Lane) := familyMaps l false ++ familyMaps l true

def calls (l : Lane) := (families l).flatMap fun f => (familyMaps l f.1).reverse

theorem inventory (l : Lane) :
    let extra := if l.tag = 0x14 then 1 else 0
    (publicMaps l).length = 21 + extra ∧ (publicMaps l).Nodup ∧
    (calls l).length = 37 + extra ∧ ((calls l).filter MapId.selector).length = 3 ∧
    inputs l false = 119 ∧ inputs l true =
      (if l.tag = 0x12 then 280 else if l.tag = 0x13 then 326 else 418) := by
  rcases l with _|(_|_) <;> decide +kernel

end MldsaGkr.Contraction.Sets
