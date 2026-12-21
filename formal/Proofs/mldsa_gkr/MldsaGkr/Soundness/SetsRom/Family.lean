import MldsaGkr.Soundness.SetsRom.Program
import MldsaGkr.Soundness.Family

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (innerRoot guardedFamily)
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

variable (p : Params) (hp : Wide p) {n : Nat}
variable {G : Verifier.Digest → List Ev → Prop} (C : ∀ x, CertG (program p hp n x) (G x))

theorem digest_family (ok : Verifier.Sets.validCount (variant p hp) n) :
    Verifier.Sets.digestProgram (variant p hp) n = guardedFamily (program p hp n) := by
  delta Verifier.Sets.digestProgram
  rw [ite_eq_left ok]

theorem family_rows (ok : Verifier.Sets.validCount (variant p hp) n) :
    RowsFit (guardedFamily (program p hp n)) :=
  digest_family p hp ok ▸ Verifier.Sets.digestProgram_rowsFit _ _

theorem family_root (n : Nat) (x) :
    RootOk (guardedFamily (program p hp n)) (innerRoot x) :=
  MldsaGkr.family_root _ x

theorem family_node (n : Nat) (x) :
    nodeAt (guardedFamily (program p hp n)) (innerRoot x) = program p hp n x :=
  MldsaGkr.family_node _ x

noncomputable abbrev familyCert : CertG (guardedFamily (program p hp n)) (anyG G) :=
  MldsaGkr.familyCert C

theorem anyD_iff (x : Verifier.Digest) (h : List Ev) :
    anyD C (innerRoot x ++ h) ↔ (C x).D h :=
  MldsaGkr.anyD_iff C x h

theorem anyError_eq (x : Verifier.Digest) (h : List Ev) :
    anyError C (innerRoot x ++ h) = (C x).ε h :=
  MldsaGkr.anyError_eq C x h

theorem splitD {h : List Ev} (hD : anyD C h) :
    ∃ x h', h = innerRoot x ++ h' ∧ (C x).D h' :=
  MldsaGkr.splitD C hD

theorem family_discount {e : ℝ≥0∞}
    (bound : ∀ x h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C x).ε h ≤ e) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (familyCert p hp C).ε h ≤ e :=
  MldsaGkr.family_discount C bound h

end MldsaGkr.Soundness.SetsRom
