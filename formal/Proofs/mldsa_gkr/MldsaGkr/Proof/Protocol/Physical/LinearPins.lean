import MldsaGkr.Verifier.Sets.Linear
import MldsaGkr.Proof.Protocol.Physical.LinearEval
import MldsaGkr.Proof.Protocol.LinearPins

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets (params tableData columnOffset portForm publicBit base iw term)
open Rows Rows.Parametric
open Profiles (Variant layout)
open Bridge.Sets (View Stack bitAt position slots streams ballStart)
open Reduction.FixedProjection (bitE)
open MldsaGkr.Reduction.RowConstraints (Wire Form)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Linear
noncomputable section

variable (v : Variant)
set_option maxRecDepth 65536

open Bridge.SignatureHash (slot)
open LeanVM.Protocol.EndToEnd.Front (sumE_eq_sum)
namespace LocalWiring
def form {A : Type} [AddCommMonoid A] (bit : Nat → A) (one : A) (t : ConstraintTable)
    (row : Nat) (name : String) (b : Nat) :=
  let f := portForm v t name b
  (if f.1 then one else 0) + (f.2.map fun c =>
    if c < (tableData v t).columns then bit (columnOffset v t row c)
    else if publicBit v t row (c-(tableData v t).columns) then one else 0).sum

-- The first coordinate is the local index in the family. The last 320
-- message bits include the two zero domain bytes and the unused high bits.
def incidence {A : Type} [AddCommMonoid A] (bit : Nat → A) (one : A) (id j : Nat) : A := Id.run do
  let a := params v
  let port := form v bit one
  let second := slot (ballStart a+1)
  let hint := base v 15 + 8*a.hintOffset
  match id with
  | 0 =>
    let r := j/32
    if r ≥ 256*a.l || j%32 ≥ 20 then return 0
    return port .zd r "f" (j%32) + bit (base v 15+8*a.challengeBytes+20*r+j%32)
  | 7 =>
    let r := j/8
    if r ≥ 256*a.k || j%8 ≥ 4 then return 0
    return bit (base v 17+4*r+j%8) + port .rd r "digit" (j%8)
  | 8 =>
    let r := j/32
    let s := r/512
    let u := r%512
    if s ≥ streams a || u ≥ 336 || j%32 ≥ 23 then return 0
    let q := 24*(u%56)+j%32
    let w := if u < 280 then iw v (8*s+u/56+1) (q/64) else term v s (q/64)
    return port .xa r "v" (j%32) + bit (64*w+q%64)
  | 9 =>
    let r := j/16
    if r ≥ 512*streams a || j%16 ≥ 9 then return 0
    return port .xa r "ord" (j%16) + if r%512 = 0 then 0 else port .xa (r-1) "nxt" (j%16)
  | 10 =>
    if j ≥ 264*8 then return 0
    let w := if j < 1024 then iw v second (1+j/64) else term v (streams a+3) (j/64-16)
    return port .sc (j/8) "y" (j%8) + bit (64*w+j%64)
  | 11 =>
    let r := j/8
    if j%8 ≥ 6 then return 0
    return port .sc r "n" (j%8) + if r = 0 then 0 else port .sc (r-1) "nxt" (j%8)
  | 12 =>
    if j ≥ a.τ then return 0
    return port .sj j "s" 0 + bit (64*second+j)
  | 13 =>
    let r := j/2
    if r ≥ 256*(a.τ+1) then return 0
    return port .sb r "cur" (j%2) + if r < 256 then 0 else port .sb (r-256) "nxt" (j%2)
  | 14 =>
    let r := j%1024/8
    if r ≥ a.ω then return 0
    if j < 1024 then return port .hd r "y" (j%8) + bit (hint+j)
    return port .hd r "py" (j%8) + if r = 0 then 0 else port .hd (r-1) "y" (j%8)
  | 15 =>
    if j ≥ 8*a.k then return 0
    return port .he 0 "e" j + bit (hint+8*a.ω+j)
  | _ =>
    if j ≥ 320 then return 0
    return bit (base v 16+j) + if 16 ≤ j ∧ j < 272 then bit (base v 14+j-16) else 0


theorem map_form {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module E A] [Module E B]
    (M : A →ₗ[E] B) (bit : Nat → A) (one : A) (t : ConstraintTable) (r : Nat) (s : String) (b : Nat) :
    M (form v bit one t r s b) = form v (fun j => M (bit j)) (M one) t r s b := by
  simp only [form,map_add,apply_ite M,map_zero,map_list_sum,List.map_map,Function.comp_def]

theorem form_eq (bit : Nat → E) (one : E) :
    form v bit one = Verifier.Sets.formAt v bit one := by
  funext t r s b
  delta Verifier.Sets.formAt
  simp only [form,sumE_eq_sum]

private theorem ret {A} (a : A) : (pure a : Id A) = a := rfl

set_option maxHeartbeats 1200000 in
theorem map_incidence {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module E A] [Module E B]
    (M : A →ₗ[E] B) (bit : Nat → A) (one : A) (id j : Nat) :
    M (incidence v bit one id j) = incidence v (fun u => M (bit u)) (M one) id j := by
  delta incidence
  split <;> simp only [Id.run,ret,apply_ite M,map_zero,map_add,map_form]

theorem incidence_eq (bit : Nat → E) (one : E) (id j : Nat) :
    incidence v bit one id j = Verifier.Sets.incidence v bit one id j := by
  delta incidence Verifier.Sets.incidence
  rw [form_eq]
  kernel_rfl

def row {p} (i : Fin (2^p)) (a j : Nat) : SparseRow E p := incidence v (cellRow i) (constantRow 1) a j

theorem row_value {p} (g : Stack (2^p)) (i : Fin (2^p)) (a j : Nat) :
    rowValue g (row v i a j) =
      Verifier.Sets.incidence v (fun k => bitE (bitAt (position g i) k)) 1 a j := by
  rw [row,map_incidence,constant_value,←incidence_eq]
  simp only [cell_value]

theorem row_eval {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 17) (rhs : Bool) (i : Fin (2^p)) (a j : Nat) :
    evalSide rhs x (row v i a j) = localWeight rhs y i *
      Verifier.Sets.incidence v (localBit rhs z wd) (if rhs then 1 else 0) a j := by
  rw [row,map_incidence,←incidence_eq]
  have h : evalSide rhs x (constantRow 1) = localWeight rhs y i * (if rhs then 1 else 0) := by
    rw [constantRow,eval_constant]
    cases rhs <;> simp [localWeight]
  simp only [eval_cell x z y wd split hz hy hw,h]
  exact (map_incidence v (LinearMap.mul E E (localWeight rhs y i)) (localBit rhs z wd)
    (if rhs then 1 else 0) a j).symm

end LocalWiring
end
end MldsaGkr.Proof.Protocol.Physical
