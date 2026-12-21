import MldsaGkr.Proof.Rom.Sets.Seeds
import MldsaGkr.Verifier.Sets.Execution
import MldsaGkr.Soundness.Program

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open Verifier.Sets (preflight_eq)

variable (p : Params) (hp : Wide p)

abbrev front (n : Nat) := Verifier.Sets.front (variant p hp) n (Profiles.schedule (variant p hp) (depth n))
abbrev openingG (d : Nat) := Verifier.Sets.openingG (Profiles.schedule (variant p hp) d)
abbrev programG := Verifier.Sets.programG (variant p hp)
abbrev program := Verifier.Sets.program (variant p hp)
abbrev witnessCodes (d : Nat) := MldsaGkr.witnessCodes (Profiles.schedule (variant p hp) d)

theorem program_off_tag {n : Nat} (outside : n = 0 ∨ Verifier.Sets.maxCount (variant p hp) < n) (d) :
    program p hp n d = .fail :=
  Verifier.Sets.program_off_tag outside d

theorem program_trace {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) (d) :
    programG p hp n d = (front p hp n d).bind fun cs =>
      (openingG p hp (depth n) cs).bind fun tr => ret (true,tr) := by
  delta programG Verifier.Sets.programG Verifier.Sets.dispatch
  rw [preflight_eq _ ok]
  rfl

theorem program_eq_verifier (n : Nat) (d) :
    (programG p hp n d).bind (fun r => ret r.1) = program p hp n d :=
  Verifier.Sets.programG_eq _ _ _

theorem fixed_table_depth {n d : Nat} (ok : validSize n d = true) :
    Verifier.Sets.validCount (variant p hp) n ∧ d = depth n ∧ 4 ≤ d ∧ d ≤ 12 :=
  Verifier.Sets.fixed_domain _ ok

theorem fixed_table_trace {n d : Nat} (ok : validSize n d = true) (x) :
    programG p hp n x = Verifier.Sets.innerProgramG (variant p hp) n d x :=
  Verifier.Sets.fixed_table_trace _ ok x

theorem fixed_table_program {n d : Nat} (ok : validSize n d = true) (x) :
    program p hp n x = Verifier.Sets.innerProgram (variant p hp) n d x :=
  Verifier.Sets.fixed_table_program _ ok x

end MldsaGkr.Soundness.SetsRom
