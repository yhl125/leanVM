import MldsaGkr.Proof.Protocol.NativeParts
import MldsaGkr.Proof.Protocol.Physical.LinearTerminal
import MldsaGkr.Proof.Protocol.Physical.NativeBF
import MldsaGkr.Proof.Protocol.Physical.LinearEntry

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open MldsaGkr.Bridge MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Profiles (Variant layout)
open Verifier.Sets (params)
open Bridge.Sets (streams slots)
variable (V : Variant)

def bitWeight (z : List E) := sumE ((List.range 64).map fun i => kernelTap z i * eOfNat (2^i))

theorem bitWeight_eq (z : List E) : bitWeight z = wordKernel z := by
  rw [bitWeight,LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,range_values]
  exact (Fin.sum_univ_eq_sum_range (fun i => kernelTap z i * eOfNat (2^i)) 64).symm

def nativeWord (rhs : Bool) (z y wd : List E) (i w : Nat) :=
  if rhs then 0 else bitWeight z * kernelTap y i * kernelTap wd w

def headElem (n p : Nat) (th : Array E) (tau pos : List E) (word : Nat → Nat → E) (lit : Nat → E)
    (i t h l : Nat) :=
  th.getD 17 0 * kernelTap pos i * kernelTap (tau.take 11) (l+32*h) *
    (word i (Verifier.Sets.iw V t l) + Keccak.SetsLinear.Native.block (·+·) V n p i t l word lit)

def outElem (n p : Nat) (th : Array E) (inst : List E) (word : Nat → Nat → E) (lit : Nat → E)
    (i t l : Nat) :=
  th.getD (19+l) 0 * kernelTap inst (i+2^p*t) * Keccak.SetsLinear.Native.output (·+·) V n p i t l word lit

def digElem (d : Verifier.Digest) (th : Array E) (tau pos : List E) (word : Nat → Nat → E)
    (lit : Nat → E) (l : Nat) :=
  th.getD 18 0 * kernelTap pos 0 * kernelTap (tau.take 2) l * (word 0 (Verifier.Sets.term V (streams (params V)+5) l)+lit d[l]!.toNat)

def nativeParts (rhs : Bool) (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (cs : List InputsMsg) (tau pos : List E) (th : Array E) (r : List E) :=
  let z := r.take 6
  let a := r.drop 6
  let y := a.take p
  let wd := a.drop p
  let bit := localBit rhs z wd
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  let constraintRows := Verifier.Sets.flatTerm V rhs bit th tau
  let b := (cs.zipIdx.map fun ((c,ts),f) => Verifier.Sets.boundaryTerm V rhs bit p f y th c ts).sum
  let o := (os.zipIdx.map fun (o,j) => th.getD (45+j) 0 * nativeOpening rhs y bit o).sum
  let headsAt := fun i => ((Verifier.Sets.heads V).zipIdx.map fun (t,h) => ∑ l ∈ range 25, headElem V n p th tau pos w lit i t h l).sum
  let outsAt := fun i => ∑ t ∈ range (slots (params V)), ∑ l ∈ range 25, outElem V n p th k.inst w lit i t l
  (if rhs then constraintRows else eqEval pos y * constraintRows) + b + o +
    (∑ i ∈ range (2^p), (headsAt i + outsAt i)) +
    (∑ l ∈ range 4, digElem V d th tau pos w lit l) +
    (if rhs then dot ((th.toList.drop 19).take 25) k.out else 0)

theorem linear_parts (rhs : Bool) (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (cs : List InputsMsg) (tau pos : List E) (th : Array E) (r : List E) :
    Verifier.Sets.linearAt V rhs n p d k os cs tau pos th r = nativeParts V rhs n p d k os cs tau pos th r := by
  let z := r.take 6
  let a := r.drop 6
  let y := a.take p
  let wd := a.drop p
  let bit := localBit rhs z wd
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  let H := headElem V n p th tau pos w lit
  let O := outElem V n p th k.inst w lit
  let head := fun i => ((Verifier.Sets.heads V).zipIdx.map fun (t,h) => ∑ l ∈ range 25, H i t h l).sum
  let outs := fun i => ∑ t ∈ range (slots (params V)), ∑ l ∈ range 25, O i t l
  delta Verifier.Sets.linearAt
  simp only [Id.run,Bind.bind,Pure.pure]
  rw [list_steps _ _ (fun (v : InputsMsg × Nat) => Verifier.Sets.boundaryTerm V rhs bit p v.2 y th v.1.1 v.1.2) _]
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
      rfl
    rw [range_steps (slots (params V)) _ (fun t => ∑ l ∈ range 25, O i t l) _]
    rotate_left
    ·
      intro t _ acc
      rw [range_steps 25 _ (O i t) acc]
      intro l _ acc
      unfold O outElem
      rfl
    change ForInStep.yield (s+head i+outs i) = _
    rw [add_assoc]
  rw [range_steps 4 _ (digElem V d th tau pos w lit) _]
  rotate_left
  · intro l _ s; rfl
  cases rhs
  · simp only [Bool.false_eq_true,ite_false,nativeParts,add_zero]
    rfl
  · rfl

end
end MldsaGkr.Proof.Protocol.Physical
