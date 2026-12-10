import MldsaGkr.Proof.Protocol.LinearTerminal
import MldsaGkr.Proof.Protocol.NativeBF
import MldsaGkr.Proof.Protocol.LinearEntry
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency KeccakGkr
open MldsaGkr.Bridge MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

local macro "unfoldLinear" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.linearAt)
  `(tactic| unfold $id:ident)

theorem bitWeight_eq (z : List E) : Keccak.bitWeight z = wordKernel z := by
  let f := fun i : Nat => kernelTap z i * eOfNat (2^i)
  change (List.range 64).foldl (fun s i => s+f i) 0 = _
  rw [← List.foldl_map (f := f) (g := (·+·)),List.foldl_add_eq_add_sum,zero_add,range_values]
  exact (Fin.sum_univ_eq_sum_range f 64).symm

def nativeOpening (rhs : Bool) (y : List E) (bit : Nat → E) (o : RowOpening) :=
  if rhs then o.value else eqEval o.position y * sumE ((eqKernel o.point).zipIdx.map fun (v,l) => v*bit (o.base+l))

def nativeWord (rhs : Bool) (z y wd : List E) (i w : Nat) :=
  if rhs then 0 else Keccak.bitWeight z * kernelTap y i * kernelTap wd w

def nativeLit (rhs : Bool) (c : Nat) := if rhs then eOfNat c else 0

def headElem (n p : Nat) (th : Array E) (tau pos : List E) (word : Nat → Nat → E) (lit : Nat → E)
    (i t h l : Nat) :=
  th.getD 17 0 * kernelTap pos i * kernelTap (tau.take 10) (l+32*h) *
    (word i (iw t l) + Native.block (·+·) n p i t l word lit)

def outElem (n p : Nat) (th : Array E) (inst : List E) (word : Nat → Nat → E) (lit : Nat → E)
    (i t l : Nat) :=
  th.getD (19+l) 0 * kernelTap inst (i+2^p*t) * Native.output (·+·) n p i t l word lit

def digElem (d : Verifier.Digest) (th : Array E) (tau pos : List E) (word : Nat → Nat → E)
    (lit : Nat → E) (l : Nat) :=
  th.getD 18 0 * kernelTap pos 0 * kernelTap (tau.take 2) l * (word 0 (term 21 l)+lit d[l]!.toNat)

def midElem (rhs : Bool) (z a : List E) (k : KeccakResult) :=
  if rhs then k.mid.value else Keccak.bitWeight z * eqEval k.mid.point (a.take k.mid.point.length) *
    prodE ((a.drop k.mid.point.length).map (1+·))

def nativeParts (rhs : Bool) (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (cs : List InputsMsg) (tau pos : List E) (th : Array E) (r : List E) :=
  let z := r.take 6
  let a := r.drop 6
  let y := a.take p
  let wd := a.drop p
  let bit := localBit rhs z wd
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  let constraintRows := rawConstraint rhs bit th tau
  let b := (cs.zipIdx.map fun ((c,ts),f) => rawBoundary rhs bit p f y th c ts).sum
  let o := (os.zipIdx.map fun (o,j) => th.getD (45+j) 0 * nativeOpening rhs y bit o).sum
  let headsAt := fun i => (heads.zipIdx.map fun (t,h) => ∑ l ∈ range 25, headElem n p th tau pos w lit i t h l).sum
  let outsAt := fun i => ∑ t ∈ range 128, ∑ l ∈ range 25, outElem n p th k.inst w lit i t l
  (if rhs then constraintRows else eqEval pos y * constraintRows) + b + o +
    (∑ i ∈ range (2^p), (headsAt i + outsAt i)) +
    (∑ l ∈ range 4, digElem d th tau pos w lit l) +
    (if rhs then dot ((th.toList.drop 19).take 25) k.out else 0) + th.getD 44 0 * midElem rhs z a k

theorem linear_parts (rhs : Bool) (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (cs : List InputsMsg) (tau pos : List E) (th : Array E) (r : List E) :
    rawLinear rhs n p d k os cs tau pos th r = nativeParts rhs n p d k os cs tau pos th r := by
  let z := r.take 6
  let a := r.drop 6
  let y := a.take p
  let wd := a.drop p
  let bit := localBit rhs z wd
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  let H := headElem n p th tau pos w lit
  let O := outElem n p th k.inst w lit
  let head := fun i => (heads.zipIdx.map fun (t,h) => ∑ l ∈ range 25, H i t h l).sum
  let outs := fun i => ∑ t ∈ range 128, ∑ l ∈ range 25, O i t l
  unfoldLinear
  simp only [Id.run,Bind.bind,Pure.pure]
  rw [list_steps _ _ (fun (v : InputsMsg × Nat) => rawBoundary rhs bit p v.2 y th v.1.1 v.1.2) _]
  rotate_left
  · rintro ⟨⟨c,ts⟩,f⟩ _ s; rfl
  rw [list_steps _ _ (fun (v : RowOpening × Nat) => th.getD (45+v.2) 0 * nativeOpening rhs y bit v.1) _]
  rotate_left
  · rintro ⟨o,j⟩ _ s; rfl
  rw [range_steps (2^p) _ (fun i => head i+outs i) _]
  rotate_left
  · 
    intro i _ s
    rw [list_steps _ _ (fun (idx : Nat × Nat) => ∑ l ∈ range 25, H i idx.1 idx.2 l) s]
    rotate_left
    · 
      rintro ⟨t,h⟩ _ acc
      rw [range_steps 25 _ (H i t h) acc]
      intro l _ acc
      unfold H headElem
      rw [←Keccak.program_block]
      rfl
    rw [range_steps 128 _ (fun t => ∑ l ∈ range 25, O i t l) _]
    rotate_left
    · 
      intro t _ acc
      rw [range_steps 25 _ (O i t) acc]
      intro l _ acc
      unfold O outElem
      rw [←Keccak.program_output]
      rfl
    change ForInStep.yield (s+head i+outs i) = _
    rw [add_assoc]
  rw [range_steps 4 _ (digElem d th tau pos w lit) _]
  rotate_left
  · intro l _ s; rfl
  cases rhs
  · simp only [Bool.false_eq_true,ite_false,nativeParts,midElem,add_zero,mul_assoc]
    rfl
  · rfl

end
end MldsaGkr.Proof.Protocol

