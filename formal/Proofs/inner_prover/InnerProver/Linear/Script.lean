import InnerProver.Linear.Emit

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover
open Bridge.Records Reduction.LinearConsistency Proof.Protocol
open MldsaGkr.Verifier (KeccakResult RowOpening)

variable {p : Nat}

theorem word_count (p : Nat) : 2^wordDim p = 2^p * 65536 := by
  rw [wordDim, pow_add, Nat.mul_comm]
  rfl

abbrev Index (p : Nat) : Type := Fin (2^wordDim p)

def read (g : Stack (2^p)) (j : Index p) : BitVec 64 :=
  g (j.cast (word_count p))

def index (i : Fin (2^p)) (a : Nat) (ha : a/64 < 65536) : Index p :=
  ⟨i.val + 2^p*(a/64), by
    rw [word_count]
    exact lt_of_lt_of_le (b := 2^p*(a/64+1)) (by rw [Nat.mul_succ]; omega)
      (Nat.mul_le_mul_left _ ha)⟩

def bump {n : Nat} (a : Vector E n) (i : Nat) (w : E) : Vector E n :=
  ⟨a.toArray.modify i (· + w), by simp⟩

/-- Contract against all bits of the same physical word. -/
def cross (g : Stack (2^p)) : Push p (Vector E (64*64)) :=
  fun i a w =>
    if h : a/64 < 65536 then
      let v := read g (index i a h)
      let start := 64*(a%64)
      each 64 fun k s => if v.getLsbD k then bump s (start+k.val) w else s
    else id

def bindBit (z : Array E) : Push p (Vector E (2^wordDim p)) :=
  fun i a w s =>
    if h : a/64 < 65536 then bump s (index i a h) (z.getD (a%64) 0 * w)
    else s

abbrev Pair : Type := Array E × Array E

/-- A basis column and the corresponding row of the bit contraction form one product. -/
def pairs (b : Vector E (64*64)) : List Pair :=
  List.ofFn fun j : Fin 64 =>
    (Array.ofFn fun k : Fin 64 => if k = j then 1 else 0,
     Array.ofFn fun k : Fin 64 => b.toArray.getD (64*j.val+k.val) 0)

def stackAt (g : Stack (2^p)) (z : Array E) : Array E :=
  Array.ofFn fun j : Index p =>
    let v := read g j
    sumRange 64 fun k => if v.getLsbD k then z.getD k 0 else 0

def terminal (g : Stack (2^p)) (r : List E) : List E :=
  let eq := eqTable r
  List.ofFn fun k : Fin 64 =>
    sumRange (2^wordDim p) fun j =>
      if (Bridge.MatrixBinding.wordView g j).toBitVec.getLsbD k then eq.getD j 0 else 0

def message (ts : List Pair) : List E :=
  ts.foldr (fun t l => addCoeffs (prodRound t) l) [0,0,0]

def rounds : Nat → List Pair → Script (List E)
  | 0, _ => .ret []
  | k+1, ts => do
    Script.sendList (wire none (message ts))
    let x ← Script.sampleE
    let r ← rounds k (ts.map fun t => prodFold t x)
    return x::r

end MldsaGkr.Prover.Linear

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Prover
open MldsaGkr.Verifier (KeccakResult RowOpening)
open Bridge.Records Reduction.LinearConsistency Proof.Protocol Linear

/-- The same sparse stream supplies the bit contraction and the first word table. -/
def lincheckScript (n p : Nat) (g : Stack (2^p)) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) : Script (List E × List E) := do
  let τ ← Script.sampleN 20
  let y ← Script.sampleN p
  let t ← Script.sampleE
  let b := emit (cross g) n os k vs τ y t (Vector.replicate _ 0)
  let z ← rounds 6 (Linear.pairs b)
  let ez := eqTable z
  let w := emit (bindBit (p := p) ez) n os k vs τ y t (Vector.replicate _ 0)
  let r ← rounds (wordDim p) [(w.toArray, stackAt g ez)]
  let s := terminal g r
  Script.sendList s
  return (r,s)

end MldsaGkr.Prover
