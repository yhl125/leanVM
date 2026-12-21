import MldsaGkr.Profiles.Certified
import MldsaGkr.Proof.Protocol.Tariff
import MldsaGkr.Proof.Protocol.Indexed.Meter

namespace MldsaGkr.Proof.Protocol.Indexed.Tariff
open Profiles (Variant layout)
open MldsaGkr.Verifier (rounds reads)
open Verifier.Sets (Kind laneArg laneHeight oodOps)
open LeanVM.Protocol.Verifier
open Protocol.Tariff (copies trees gadget keccakLayer)

def shift (v : Variant) (p : Nat) := (layout v).degree * 2^p
def rowMix (v : Variant) (p : Nat) := Physical.Row.dim v p + ((layout v).equations+6-1)
def linearMix (v : Variant) (p : Nat) := 20+p+((layout v).linearItems-1)

def product (v : Variant) (p : Nat) := [0] ++ List.replicate 6 0 ++
  trees p (rowMix v p) (Verifier.Sets.Data.productRhos v)

def row (v : Variant) (p : Nat) :=
  let k := Physical.Row.dim v p
  List.replicate (k+1) 0 ++ copies (rounds 4 k) 4 ++
    copies ((Verifier.Sets.Data.rowTemplates v).flatMap (fun t => reads (t.columns-t.views))) 0 ++
    List.replicate 11 (laneHeight v p)

def linear (p t : Nat) := List.replicate (20+p+1) 0 ++ copies (rounds 2 (23+p)) 2 ++
  List.replicate 64 t

def family (v : Variant) (p : Nat) (f : Kind) (t : Nat) :=
  gadget p f.family (f.layers v) f.extra t

/-- Only the final slice reads depend on the following family. -/
def keccak (v : Variant) (p : Nat) :=
  let k := laneArg v p + 7
  List.replicate k 0 ++ List.replicate 25 6 ++
    List.replicate 5 0 ++ List.replicate keccakSegmentBits 0 ++ [2] ++
    (List.replicate keccakDepth (keccakLayer (k-4+keccakSegmentBits))).flatten ++
    [0] ++ copies (rounds 2 (k+qkeccakSlotBits)) 2 ++ List.replicate kBits (p+21)

end MldsaGkr.Proof.Protocol.Indexed.Tariff

namespace MldsaGkr.Proof.Protocol.Indexed
open Profiles (Variant)
open Verifier.Sets (Kind)
open MldsaGkr.Verifier (ringOps)
variable (v : Variant)

def rootFee (k l : Nat) := l.choose 2 * (17+k)
def pairCosts := Protocol.Tariff.copies ringOps 0 ++ Protocol.Tariff.copies ringOps 0

def familyStart (p : Nat) : List Kind → Nat
  | [] => Tariff.linearMix v p
  | .sixteen::_ => p+21
  | .eight::_ => p+20
  | .single::_ => p+17
  | .pointwise::_ => p+17

def familyFees (p : Nat) : List Kind → List Nat
  | [] => []
  | f::fs => Tariff.family v p f (familyStart v p fs) ++ familyFees p fs

def pairFees (p fee : Nat) := Protocol.Tariff.copies (Verifier.Sets.oodOps p) fee ++ Tariff.product v p
def rowFees (p : Nat) := Tariff.row v p ++ Tariff.keccak v p
def dataFees (p fee : Nat) := pairFees v p fee ++ (rowFees v p ++ familyFees v p Physical.families)
def coverFees (p fee t : Nat) := dataFees v p fee ++ Tariff.linear p t
theorem coverFees_stages (p fee t : Nat) : coverFees v p fee t =
    Protocol.Tariff.copies (Verifier.Sets.oodOps p) fee ++ Tariff.product v p ++ Tariff.row v p ++ Tariff.keccak v p ++
      Tariff.family v p .sixteen (p+20) ++ Tariff.family v p .eight (p+17) ++ Tariff.family v p .single (p+17) ++
      Tariff.family v p .pointwise (Tariff.linearMix v p) ++ Tariff.linear p t := by
  delta coverFees dataFees pairFees rowFees Physical.families Verifier.Sets.families
  simp only [familyFees,familyStart,
    List.append_nil,List.append_assoc]

def frontCosts (k l : Nat) := List.replicate 5 (rootFee k l) ++
  coverFees v k (Tariff.shift v k) (6*l) ++ pairCosts

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem covered_all {k : Nat} (ok : Verifier.Sets.DepthOK v k) :
    let l := (Profiles.schedule v k).ℓ₀
    covered (Profiles.prefixOpsFor v k) (frontCosts v k l) (Profiles.fees v k l) = true := by
  simp only [frontCosts,rootFee,Nat.choose_two_right]
  obtain ⟨lo,hi⟩ := ok
  cases v
  · change k ≤ 23 at hi
    interval_cases k <;> decide +kernel
  · change k ≤ 22 at hi
    interval_cases k <;> decide +kernel

end MldsaGkr.Proof.Protocol.Indexed
