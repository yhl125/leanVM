import LeanVM.Prover.Fast.Prover
import MldsaGkr.Commitments

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- Evaluate arbitrary claim weights directly in WHIR order, with the six lane
bits first. Only the small point and claim lists are traversed per entry. -/
def openingBasis (μ : Nat) (scales : List E) (claims : List StackClaim) : Array E :=
  Array.ofFn (n := 2 ^ μ) fun i =>
    let x := cubePoint μ i.val
    let y := x.drop 6 ++ x.take 6
    dot scales (claims.map fun c => c.1 y)

/-- The stack and weight arrays feed the very same levels for both input forms. -/
def Opening.openTables (p : Nat) (stack : Array K) (count : Nat)
    (basis : List E → Array E) : Script Unit := do
  let c ← Script.sampleE
  levelsA (16+p) (config (generated p)) (basis (powers c count)) (stackTableA (16+p) stack)

def openingScript (p : Nat) (stack : Array K) (claims : List StackClaim) : Script Unit :=
  Opening.openTables p stack claims.length fun scales => openingBasis (16+p) scales claims

/-- Use the prover's block scatter when ring switches supply descriptions.
Unlike Spec.Prover.Whir.openingFast the schedule always comes from the profile. -/
def openingScatter (p : Nat) (stack : Array K) (claims : List ClaimDesc) : Script Unit :=
  Opening.openTables p stack claims.length fun scales => basisTableA (16+p) scales claims

end MldsaGkr.Prover
