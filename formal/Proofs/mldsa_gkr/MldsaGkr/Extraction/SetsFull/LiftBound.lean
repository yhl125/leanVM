import MldsaGkr.Extraction.LiftBound
import MldsaGkr.Extraction.SetsFull.Lift

namespace MldsaGkr.Extraction.SetsFull.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem legacy_lift {d : ℕ} (lo : 4 ≤ d) (hi : d ≤ 12) :
    WhirExt.liftErrorS (Profiles.schedule (variant p hp) d) ≤ liftError := by
  delta WhirExt.liftErrorS liftError
  gcongr
  exact_mod_cast WhirExt.Sets.fixed_roundListSum_le p hp lo hi

theorem legacy_exact (n : Count) (Q : ℕ) :
    SetsBase.Scheduled.innerErrorRom p hp Q n.depth ≤ SetsBase.innerErrorRom p hp Q n.depth := by
  have lo := depth_ge n.val
  have hi := fixed_table_depth n.bounded
  have hr := SetsBase.Scheduled.skInner_roots p hp ((Verifier.Sets.count_depth _ _).mp (legacy_tag p hp n)).2
  rw [SetsBase.Scheduled.skeleton_eq p hp lo (by omega)] at hr
  delta SetsBase.Scheduled.innerErrorRom SetsBase.innerErrorRom
  change SetsBase.rootCount p hp n.depth = SetsBase.Scheduled.rootCount p hp n.depth at hr
  rw [← hr]
  dsimp only
  exact add_le_add (add_le_add le_rfl (legacy_lift p hp lo hi)) le_rfl

end MldsaGkr.Extraction.SetsFull.Scheduled
