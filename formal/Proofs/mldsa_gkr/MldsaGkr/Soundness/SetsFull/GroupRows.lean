import MldsaGkr.Soundness.SetsFull.WholePrice

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Proof.Protocol
open MldsaGkr.Verifier (Op EvOp Fits StartsGroup groupWidth rawError)
open LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram

variable (p : Params) (hp : Wide p)

private theorem rows_suffix (d : Nat) (base events : List Ev) (tail : List Op) :
    rowsFrom (Profiles.suffixSchedule (variant p hp) d)
      (Indexed.atHistory (variant p hp) d (base++events)) tail <:+
    rowsFrom (Profiles.suffixSchedule (variant p hp) d)
      (Indexed.atHistory (variant p hp) d base) (events.map EvOp ++ tail) := by
  induction events generalizing base with
  | nil => simp
  | cons e es ih =>
    simpa only [List.append_assoc,List.singleton_append,Indexed.cursor_snoc,List.map_cons,
      List.cons_append,List.nil_append,rowsFrom] using
      (ih (base++[e])).trans (List.suffix_append
        (currentRow (Indexed.atHistory (variant p hp) d base) (EvOp e) (es.map EvOp ++ tail)) _)

theorem aligned_group {n x h q} (ok : Verifier.Sets.validCount (variant p hp) n)
    (reach : (SetsRom.program p hp n x).Reachable h) (boundary : Boundary h)
    (after : (SetsRom.program p hp n x).after h = some q) (starts : StartsGroup q) :
    ∃ (tail : List Op) (row : Occurrence),
      h.map EvOp ++ tail = Verifier.Sets.programOps (variant p hp) (Profiles.schedule (variant p hp) (depth n)) ∧
      Fits (fun _ => True) tail q ∧ row ∈ Profiles.events (variant p hp) (depth n) ∧
      row.work = grindBits h ∧ row.draws = groupWidth tail ∧
      (cert p hp n x).ε h ≤ rawError row.numerator ∧
      ((cert p hp n x).D h → esc (cert p hp n x).D h q ≤ rawError row.numerator) := by
  obtain ⟨tail,eq,fit⟩ := (SetsRom.full_fits p hp ok x).history after
  obtain ⟨op,os,rfl,move⟩ : ∃ op os, tail = op::os ∧ op.boundary = none := by
    cases fit <;> simp [StartsGroup] at starts
    all_goals exact ⟨_,_,rfl,rfl⟩
  obtain ⟨g,last⟩ := Option.isSome_iff_exists.mp (lastWork_iff.mpr boundary)
  have bits : g=grindBits h := by simpa only [last,Option.getD_some] using lastWork_value h
  let v := variant p hp
  let c := Indexed.atHistory v (depth n) h
  have prev : c.lastWork=some g := last
  let r : Occurrence := ⟨g,groupWidth (op::os),c.numerator⟩
  have row : r ∈ rowsFrom (Profiles.suffixSchedule v (depth n)) c (op::os) := by
    simp [rowsFrom,currentRow,prev,move,r]
  have suffix := rows_suffix p hp (depth n) [] h (op::os)
  simp only [List.nil_append,eq] at suffix
  have mem : r ∈ Profiles.events v (depth n) := by
    delta Profiles.events Profiles.eventsFor
    simp only [max_self,List.append_assoc]
    exact suffix.subset row
  have price : (cert p hp n x).ε h ≤ rawError r.numerator := cert_charge p hp ok reach boundary
  refine ⟨op::os,r,eq,fit,mem,bits,rfl,price,fun failure => ?_⟩
  refine ((cert p hp n x).group reach boundary after ?_ failure).trans price
  cases q <;> simp_all [StartsGroup]

end MldsaGkr.Soundness.SetsFull
