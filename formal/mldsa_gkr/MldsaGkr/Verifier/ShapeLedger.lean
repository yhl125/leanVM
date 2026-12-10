import MldsaGkr.Verifier.Schedule
import MldsaGkr.Verifier.Groups

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram

def Op.boundary : Op → Option Nat
  | .read | .commit _ _ => some 0 | .work b => some b | .draw | .query => none

def groupWidth (ops : List Op) := (ops.takeWhile (fun e => e.boundary.isNone)).count .draw

def advance (rows : List GroupRow) (prev : Option Nat) (o : Op) :=
  if prev.isSome && o.boundary.isNone then rows.tail else rows

def agree (rows : List GroupRow) (prev : Option Nat) : List Op → Bool
  | [] => rows.isEmpty
  | o :: os =>
    (if prev.isSome && o.boundary.isNone then
      rows.head?.any (fun r => some r.grind == prev && r.k == groupWidth (o::os))
      else true) && agree (advance rows prev o) o.boundary os

def Op.commitShape : Op → Option (Nat × Nat)
  | .commit ht w => some (ht,w)
  | _ => none

def levelShapes (p : Nat) : List (Nat × Nat) := go true (16+p) ((LeanVM.Parameters.Whir.ladder (16+p) 1).getD [])
where
  go : Bool → Nat → List LeanVM.Parameters.Whir.Level → List (Nat × Nat)
    | _, _, [] => []
    | first, v, lv::l => (v-lv.fold+lv.logInvRate, (if first then 1 else 2)*2^lv.fold) ::
        go false (v-lv.fold) l

def noFresh (μ : Nat) : List Op → Bool
  | [] => true
  | o::os => (!(o == .work 15 && (draws μ).isPrefixOf os)) && noFresh μ os

def checkedShape (p : Nat) : Bool :=
  agree (groups (2^p) p) (some 0) (programOps p) &&
  (programOps p).filterMap Op.commitShape == levelShapes p &&
  rootShape p == (11+p,64) && noFresh (16+p) ((programOps p).drop 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checkedShape_all {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 12) : checkedShape p = true := by
  interval_cases p <;> decide +kernel

variable {α : Type} {t : List Op} {Q : α → Prop}

def StartsGroup : VerifierProgram α → Prop
  | .sample _ | .query _ _ _ => True
  | _ => False

end MldsaGkr.Verifier
