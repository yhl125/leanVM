import MldsaGkr.Verifier.Sets.Schedule
import MldsaGkr.Profiles.Occurrences

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound

private def scalarOnly : Op → Bool
  | .read | .draw => true
  | _ => false

private theorem scalarMoves {α : Type} {Q : α → Prop} {ops : List Op} {P : VerifierProgram α}
    (fit : Fits Q ops P) (plain : ops.all scalarOnly = true) (B : Nat) : NoCommit B P := by
  induction fit with
  | ret => exact Moves.pure trivial
  | fail => trivial
  | read _ ih | draw _ ih => exact fun x => ih x (by simpa [scalarOnly] using plain)
  | work | commit | query => simp [scalarOnly] at plain

theorem reducedMoves (v : Variant) (n p : Nat) (hp : DepthOK v p) (d : Digest) (B : Nat) :
    NoCommit B (reducedClaims v n p d) := by
  refine scalarMoves (reductionsFit v n p hp.1 d) ?_ B
  rw [transcript_eq v hp]
  have rd (k) : (reads k).all scalarOnly = true := by simp [reads,scalarOnly]
  have dr (k) : (draws k).all scalarOnly = true := by simp [draws,scalarOnly]
  delta exchangeOps Profiles.Exchange.ops
  simp [List.all_flatMap,List.all_flatten,rd,dr]

theorem reduced_rows (v : Variant) (n p : Nat) (hp : DepthOK v p) (d : Digest) :
    Rows (fun _ => True) (reducedClaims v n p d) := (reducedMoves v n p hp d 64).rows

theorem program_rows (v : Variant) (n : Nat) (d : Digest) :
    Rows (fun _ => True) (program v n d) := by
  rw [program,dispatch]
  cases ok : preflight v n with
  | none => trivial
  | some s =>
    obtain ⟨hp,cap,_,rfl⟩ := preflight_checked ok
    have hc := Profiles.commitment_rows v hp.1 (by omega)
    exact Rows.bind (Rows.bind (shapeMoves 64 n _).rows fun _ _ =>
      Rows.bind (hc []).1 fun _ _ => reduced_rows v n _ hp d) fun cs _ =>
        Rows.bind (hc cs).2.2.1 fun _ _ => Rows.ret trivial

end MldsaGkr.Verifier.Sets
