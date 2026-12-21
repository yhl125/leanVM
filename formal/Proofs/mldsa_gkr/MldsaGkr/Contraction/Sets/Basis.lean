import MldsaGkr.Contraction
import MldsaGkr.Verifier.Sets.Gadget

namespace MldsaGkr.Contraction.Sets

set_option genSizeOf false
set_option genInjectivity false

set_option genCtorIdx false in
inductive Lane
  | ml44
  | wide (v : Profiles.Variant)

def Lane.tag : Lane → UInt8
  | .ml44 => 0x12
  | .wide .dsa65 => 0x13
  | .wide .dsa87 => 0x14

theorem Lane.tag_injective : Function.Injective Lane.tag := by
  rintro (_|(_|_)) (_|(_|_)) h <;> first | rfl | contradiction

def Lane.stem : Lane → String
  | .ml44 => "mldsa/"
  | .wide .dsa65 => "dsa65/"
  | .wide .dsa87 => "dsa87/"

def Lane.limit : Lane → Nat
  | .ml44 => 24
  | .wide v => Verifier.Sets.maxDepth v

def admitted (l : Lane) (n : Nat) := 1 ≤ n ∧ n ≤ 2^l.limit
def profile (l : Lane) (p : Nat) := 4 ≤ p ∧ p ≤ l.limit

theorem count_profile (l : Lane) {n : Nat} (ok : admitted l n) : profile l (depth n) := by
  cases l with
  | ml44 => exact Contraction.count_profile n ok.2
  | wide v => exact ((Verifier.Sets.count_depth v n).mp ok).2

def Lane.base : Lane → Nat
  | .ml44 => 16
  | .wide v => (Profiles.layout v).base

def Lane.slotBits : Lane → Nat
  | .ml44 => 7
  | .wide v => (Profiles.layout v).keccakLog

def Lane.linearItems : Lane → Nat
  | .ml44 => 685
  | .wide v => (Profiles.layout v).linearItems

def Lane.rowLog : Lane → Nat
  | .ml44 => 14
  | .wide v => (Profiles.layout v).rowLog

def Lane.openings : Lane → Nat
  | .ml44 => 615
  | .wide v => (Profiles.layout v).openings

def families : Lane → List (Bool × Nat)
  | .ml44 => Contraction.families
  | .wide _ => Verifier.Sets.families.map fun f => (f.family == .pw, 10 + f.extra)

theorem family_logs (v : Profiles.Variant) :
    (families (.wide v)).map Prod.snd = (Profiles.layout v).familyLogs := by
  cases v <;> rfl

end MldsaGkr.Contraction.Sets
