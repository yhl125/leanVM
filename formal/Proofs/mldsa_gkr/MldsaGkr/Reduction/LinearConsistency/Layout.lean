import MldsaGkr.Bridge.ConstraintWiring.Families

namespace MldsaGkr.Reduction.LinearConsistency
open MldsaGkr.Bridge.ConstraintWiring

inductive ThetaTerm where
  | wiring (s : Fin 19) | outLane (l : Fin 25) | middle | opening (o : Fin 615)
  | stage (fam : Fin 3) (h : Fin 8) | pwClaim
  deriving DecidableEq

abbrev termCount := 19 + 25 + 1 + 615 + 3 * 8 + 1
def batchDegree := termCount - 1

def ThetaTerm.exponent : ThetaTerm → Fin termCount
  | .wiring s => ⟨s, by have := s.isLt; unfold termCount; lia⟩
  | .outLane l => ⟨19+l, by have := l.isLt; unfold termCount; lia⟩
  | .middle => ⟨44, by decide⟩
  | .opening o => ⟨45+o, by have := o.isLt; unfold termCount; lia⟩
  | .stage f h => ⟨660+8*f+h, by have := f.isLt; have := h.isLt; unfold termCount; lia⟩
  | .pwClaim => ⟨684, by decide⟩

def termAt (j : Fin termCount) : ThetaTerm :=
  if a : j.val < 19 then .wiring ⟨_,a⟩ else
  if b : j.val < 44 then .outLane ⟨j.val-19, by lia⟩ else
  if j.val = 44 then .middle else
  if c : j.val < 660 then .opening ⟨j.val-45, by lia⟩ else
  if d : j.val < 684 then .stage ⟨(j.val-660)/8, by lia⟩ ⟨(j.val-660)%8, by lia⟩
  else .pwClaim

@[simp] theorem termAt_exponent (t : ThetaTerm) : termAt t.exponent = t := by
  cases t with
  | wiring s => revert s; decide +kernel
  | outLane l => revert l; decide +kernel
  | opening o => revert o; decide +kernel
  | stage f h => revert f h; decide +kernel
  | middle | pwClaim => rfl

@[simp] theorem exponent_termAt (j : Fin termCount) : (termAt j).exponent = j := by
  have hj : j.val < 685 := j.isLt
  unfold termAt
  split_ifs <;> apply Fin.ext <;> simp only [ThetaTerm.exponent] <;> lia

/-- once(0).chain(7..17), in match-arm order. -/
def familyLoop := 0 :: List.range' 7 10
def pinFamilies := [Family.responseBits, .highBits, .matrixCandidate, .matrixCounter, .challengeByte, .challengeCounter, .signBit, .challengeRecurrence, .hintIndex, .hintEndpoint, .messagePrefix]

def pinSlot : Family → Fin 19
  | .responseBits => 0 | .highBits => 7 | .matrixCandidate => 8 | .matrixCounter => 9 | .challengeByte => 10 | .challengeCounter => 11
  | .signBit => 12 | .challengeRecurrence => 13 | .hintIndex => 14 | .hintEndpoint => 15 | .messagePrefix => 16

inductive Slot where
  | pins (f : Family) | reserved | permutationHead | digestLane
  deriving DecidableEq

def slot (s : Fin 19) : Slot :=
  match (familyLoop.zip pinFamilies).lookup s.val with
  | some f => .pins f
  | none => if s = 17 then .permutationHead else if s = 18 then .digestLane else .reserved

theorem wiring_slot_family :
    (∀ f, slot (pinSlot f) = .pins f) ∧ slot 17 = .permutationHead ∧ slot 18 = .digestLane ∧
    (∀ s : Fin 19, slot s = .reserved ↔ 1 ≤ s.val ∧ s.val ≤ 6) :=
  ⟨by intro f; cases f <;> decide, by decide, by decide, by decide⟩

theorem reserved_slots_empty (s : Fin 19) (lo : 1 ≤ s.val) (hi : s.val ≤ 6) :
    s.val ∉ familyLoop ∧ slot s = .reserved := by
  revert s
  decide

def dims : List Nat := [15,15,15,15,13,20,19,13,18,17,12,12,6,15,11,5,9,10,2]
def locationDim := dims.foldl max 0
def localDim (f : Family) := dims[(pinSlot f).val]'(by cases f <;> decide)
theorem local_le (f : Family) : localDim f ≤ locationDim := by cases f <;> decide

end MldsaGkr.Reduction.LinearConsistency
