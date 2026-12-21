import MldsaGkr.Profiles.Transcript
import MldsaGkr.Security128.Ledger

namespace MldsaGkr.Profiles
open MldsaGkr.Verifier MldsaGkr.Proof.Rom LeanVM.Protocol.Verifier
open Security128 (allowance)
variable {p : Nat}

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def formCost (base : Nat) (pre : List Op) (s : Schedule p) :=
  let cfg := config s
  let full := pre ++ [.draw] ++ whirOps (base+p) 0 cfg
  2*2^p + pathHashes (base+p) cfg + 1 + duplexCost full 0 false

def proofCost (base height : Nat) (pre : List Op) (s : Schedule p) :=
  1 + duplexCost pre 0 false + (4 + whirCost height (base+p) (config s) + 4)/4

def QVFor (base height : Nat) (pre : List Op) (s : Schedule p) :=
  max (formCost base pre s) (proofCost base height pre s)

theorem QV_44 (s : Schedule p) : QV s = QVFor 16 (p+11) (prefixOps p) s := rfl

def calls (x : Variant) (p : Nat) :=
  QVFor 17 (p+12) (prefixOpsFor x p) (schedule x p)

abbrev QueryFacts (x : Variant) (p : Nat) : Prop :=
  let s := schedule x p
  let v := (row x p).record.1
  let pre := prefixOpsFor x p
  let f := formCost 17 pre s
  let q := proofCost 17 (p+12) pre s
  f = (row x p).form ∧ q = (row x p).proof ∧ f ≤ v ∧ q ≤ v ∧
  calls x p = v ∧ calls x p ≤ v ∧ calls x p + 90 ≤ allowance p ∧
  max LeanVM.verifierQueries (max v 512) + 1 ≤ allowance p ∧ allowance p ≤ 2^26 ∧
  v * s.levels.length ≤ 2^64 ∧ 4*v ≤ LeanVM.verifierPermCalls

def queryOK (x : Variant) (p : Nat) := decide (QueryFacts x p)

theorem query_bounds (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) : QueryFacts x p := by
  suffices queryOK x p = true from of_decide_eq_true this
  cases x <;> interval_cases p <;> decide +kernel

end MldsaGkr.Profiles
