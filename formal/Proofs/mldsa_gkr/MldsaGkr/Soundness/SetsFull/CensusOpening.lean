import MldsaGkr.Soundness.SetsFull.Census

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (whirOps)
open MldsaGkr.Census (Weight classWeight)
open MldsaGkr.Verifier (Op)

theorem charge_scan (p : Params) (hp : Wide p) {d : Nat}
    (ok : Verifier.Sets.DepthOK (variant p hp) d) (w : Weight)
    (os : List Op) (fs : List Nat) (initial cost : Nat) (h : Census.Earns w os fs cost)
    (no : os.count .query = 0) :
    let s := Profiles.suffixSchedule (variant p hp) d
    ((Profiles.scanRows s (os ++ whirOps (17+d) 0 (config s)) fs initial).map
      (fun r => w r.work r.numerator)).sum = cost + classWeight w (levelPrices s.levels) := by
  rw [show 17+d = 16+(d+1) by omega]
  exact Profiles.scan_total _ (SetsRom.suffix_checked p hp ok) w os fs initial cost h no

end MldsaGkr.Soundness.SetsFull
