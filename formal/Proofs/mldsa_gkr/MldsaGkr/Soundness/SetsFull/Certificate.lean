import MldsaGkr.Soundness.SetsFull.Front

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound
open Proof.Protocol
open scoped ENNReal

variable (p : Params) (hp : Wide p) {n : Nat}

alias claims_ok := Indexed.claims_ok
alias soundProgram := Indexed.soundProgram
noncomputable abbrev finish := @Indexed.finish
noncomputable abbrev soundSpec := @Indexed.soundSpec

/-- The same potential as the interactive proof, restricted to actual group starts.
    Counts outside the reader domain have the failure certificate. -/
noncomputable def cert (n : Nat) (x : Verifier.Digest) :
    CertG (SetsRom.program p hp n x) (SetsRom.TraceGood p hp n x) :=
  if ok : Verifier.Sets.validCount (variant p hp) n then onGroups (Indexed.cert p hp ok x)
  else (Spec.dead : Spec (SetsRom.program p hp n x) (fun _ => False)
    (fun b h => b=false ∨ SetsRom.TraceGood p hp n x h) 0 0 0).toCertG

theorem cert_start (ok : Verifier.Sets.validCount (variant p hp) n) (x) :
    (cert p hp n x).D [] := by
  rw [cert, dite_eq_left ok]
  exact (Indexed.soundSpec p hp ok x).start_D [] rfl

noncomputable def candidateCert (ok : Verifier.Sets.validCount (variant p hp) n) (x) :
    CertG (SetsRom.program p hp n x) (SetsRom.GoodCand p hp n x) :=
  { cert p hp n x with
    final := fun hr ha hd => SetsRom.goodCand_of_trace p hp ok ha ((cert p hp n x).final hr ha hd) }

theorem cert_le (ok : Verifier.Sets.validCount (variant p hp) n) (x h) :
    (cert p hp n x).ε h ≤ (Indexed.cert p hp ok x).ε h := by
  rw [cert,dite_eq_left ok]
  delta onGroups
  dsimp only
  split
  · exact le_rfl
  · exact zero_le

end MldsaGkr.Soundness.SetsFull
