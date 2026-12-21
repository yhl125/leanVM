import MldsaGkr.Verifier.Sets.Linear
import MldsaGkr.Proof.Protocol.Physical.RowProgram
import MldsaGkr.Proof.Protocol.Physical.LinearEval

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

namespace LocalWiring

def fields : List (ConstraintTable × String × Nat) :=
  [(.zd,"f",20),(.zd,"zc",23),(.rd,"r",23),(.rd,"digit",4),(.xa,"v",23),(.xa,"ord",9),
   (.xa,"nxt",9),(.sc,"y",8),(.sc,"n",6),(.sc,"nxt",6),(.sj,"s",1),(.sb,"cur",2),
   (.sb,"nxt",2),(.hd,"y",8),(.hd,"py",8),(.he,"e",8*(params v).k)]

def printed (x : View) (t : ConstraintTable) (r : Nat) (name : String) :=
  let c := Row.column v x t r
  let u := publicBit v t r
  port name ((Row.template (params v) t c u).read c (Row.primary (params v) t)).2

set_option maxHeartbeats 16000000 in
private theorem port_table (t : ConstraintTable) (c u : Nat → Bool) :
    ((Row.template (params v) t c u).read c (Row.primary (params v) t)).2 =
      (Row.ports v t).map (fun q => (q.1,q.2.map (Wire.bit c u))) := by
  cases v <;> cases t <;> kernel_rfl

private theorem port_map (ps : Ports Wire) (s : String) (f : Wire → Bool) :
    port s (ps.map (fun q => (q.1,q.2.map f))) = (port s ps).map f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    by_cases eq : s = a
    · subst a; simp [port]
    · simpa [port,List.lookup,beq_eq_false_iff_ne.mpr eq] using ih

set_option maxHeartbeats 12000000 in
private theorem encoding :
    ∀ a ∈ fields v, (port a.2.1 (Row.ports v a.1)).length = a.2.2 ∧
      ∀ b ∈ List.range a.2.2, let f := portForm v a.1 a.2.1 b
        noRepeat v a.1 f ∧ (affine v a.1 f == (Row.portAt v a.1 a.2.1 b).form) = true := by
  unfold noRepeat
  cases v <;> decide +kernel

theorem printed_len (x : View) {t s w} (hs : (t,s,w) ∈ fields v) (r : Nat) :
    (printed v x t r s).length = w := by
  rw [printed,port_table,port_map,List.length_map]
  exact (encoding v _ hs).1

def scalar (x : View) (t : ConstraintTable) (r : Nat) (s : String) (b : Nat) :=
  Verifier.Sets.formAt v (fun a => bitE (bitAt x a)) 1 t r s b

theorem scalar_eq (x : View) {t s w} (hs : (t,s,w) ∈ fields v) (r b : Nat) (hb : b < w) :
    scalar v x t r s b = bitE ((printed v x t r s)[b]!) := by
  have enc := (encoding v (t,s,w) hs).2 b (List.mem_range.mpr hb)
  let c := Row.column v x t r
  let u := publicBit v t r
  have bit : (printed v x t r s)[b]! = (Row.portAt v t s b).bit c u := by
    rw [getElem!_pos (printed v x t r s) b (by rw [printed_len v _ hs]; exact hb)]
    have h : b < (port s (Row.ports v t)).length := by rw [(encoding v _ hs).1]; exact hb
    simp only [printed,port_table,port_map,List.getElem_map,Row.portAt,List.getD_eq_getElem _ _ h,c,u]
  rw [bit,← Wire.value_bit]
  have e : affine v t (portForm v t s b) = (Row.portAt v t s b).form := eq_of_beq enc.2
  rw [←e,affine,Form.value,List.sum_toFinset _ enc.1,scalar]
  delta Verifier.Sets.formAt
  dsimp only
  rw [LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,List.map_map]
  refine congrArg₂ (· + ·) rfl ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,index]
  split <;> rfl

end LocalWiring
end
end MldsaGkr.Proof.Protocol.Physical
