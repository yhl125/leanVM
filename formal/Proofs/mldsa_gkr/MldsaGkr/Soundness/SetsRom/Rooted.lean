import MldsaGkr.Soundness.SetsRom.Nonce
import MldsaGkr.Soundness.Rooted

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

variable (p : Params) (hp : Wide p) {n : Nat} {x : Verifier.Digest} {G : List Ev → Prop} {e : ℝ≥0∞}

noncomputable abbrev closeRoot
    (F : Spec (program p hp n x) (fun h => h=[]) (fun b h => b=false ∨ G h) e 0 0) :=
  MldsaGkr.closeRoot F

theorem rooted_discount
    (F : Spec (program p hp n x) (fun h => h=[]) (fun b h => b=false ∨ G h) e 0 0) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ grindBits h * (closeRoot p hp F).toCertG.ε h ≤ e :=
  MldsaGkr.rooted_discount F h

theorem capped_discount (ok : Verifier.Sets.validCount (variant p hp) n) {L}
    (F : Spec (program p hp n x) (fun _ => False) (fun b h => b=false ∨ G h) e L 0)
    (bound : ∀ h, (2:ℝ≥0∞)⁻¹^grindBits h * F.toCertG.ε h ≤ e) (h) :
    (2:ℝ≥0∞)⁻¹^min (grindBits h) 64 * F.toCertG.ε h ≤ e :=
  MldsaGkr.capped_discount F (nonce_cap p hp ok) bound h

end MldsaGkr.Soundness.SetsRom
