import Std

universe u

namespace MldsaGkr.Rows

instance : XorOp Bool := ⟨Bool.xor⟩
instance : AndOp Bool := ⟨Bool.and⟩
instance : Complement Bool := ⟨Bool.not⟩

abbrev Ports (B : Type) := List (String × List B)
abbrev Outputs (B : Type) := List B × Ports B

/-- Each gate continuation reads the supplied committed bit, even on a bad row. -/
inductive Program (B A : Type) where
  | gate (left right : B) (next : B → Program B A)
  | ret (value : A)

namespace Program

variable {B A D : Type}

def bind (p : Program B A) (f : A → Program B D) : Program B D :=
  match p with
  | .ret a => f a
  | .gate l r k => .gate l r (fun b => (k b).bind f)

instance : Monad (Program B) where
  pure := .ret
  bind := bind

/-- Bit i is set precisely when Appendix A allocated a column for the ith AND.
    With a literal operand the product is an affine form and costs no column. -/
def allocate [AndOp B] (p : Program B A) (mask : Nat) : Program B A :=
  match p with
  | .ret a => .ret a
  | .gate l r k =>
    let next := fun b => (k b).allocate (mask / 2)
    if mask % 2 = 1 then .gate l r next else next (l &&& r)

/-- AND residuals in allocation order. The supplied column count must match. -/
def inspect [XorOp B] [AndOp B] : Program B A → List B → Option (List B × A)
  | .ret a, [] => some ([], a)
  | .gate l r k, b :: bs => do
    let (checks, a) ← (k b).inspect bs
    return ((b ^^^ (l &&& r)) :: checks, a)
  | _, _ => none

/-- Follow actual committed columns to read ports independently of their verdict. -/
def read (p : Program B A) (col : Nat → B) (i : Nat) : A :=
  match p with
  | .ret a => a
  | .gate _ _ k => (k (col i)).read col (i+1)

def eval [AndOp B] : Program B A → A
  | .ret a => a
  | .gate l r k => (k (l &&& r)).eval

end Program

abbrev Circuit (B : Type) := Program B (Outputs B)

namespace Circuit

variable {B : Type}

/-- The circuit appends the zero and product-zero equations after the AND equations. -/
def residuals [XorOp B] [AndOp B] (p : Circuit B) (aux : List B) :
    Option (List B × Ports B) := do
  let (ands, zeros, ports) ← p.inspect aux
  return (ands ++ zeros, ports)

def accepts (c : Circuit Bool) (aux : List Bool) (P : Ports Bool → Prop) : Prop :=
  ∃ checks ports, c.residuals aux = some (checks, ports) ∧
    (∀ b ∈ checks, b = false) ∧ P ports

end Circuit

/-- Little-endian input columns, with public constants broadcast across lanes. -/
def wires {B : Type u} (col : Nat → B) (start width : Nat) := (List.range width).map (fun i => col (start+i))

def bits (x width : Nat) := (List.range width).map x.testBit

def value : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

def port {B : Type} (name : String) (ps : Ports B) : List B := (ps.lookup name).getD []

end MldsaGkr.Rows
