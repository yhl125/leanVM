import MldsaGkr.Profiles.Schedule
import MldsaGkr.Relation

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Protocol.Compile VerifierProgram

def params : Variant → MLDSA.Spec.Params
  | .dsa65 => MLDSA.Spec.p65
  | .dsa87 => MLDSA.Spec.p87

theorem wide (v : Variant) : MldsaGkr.Rows.Parametric.Wide (params v) := by
  cases v
  · exact MldsaGkr.Rows.Parametric.wide65
  · exact MldsaGkr.Rows.Parametric.wide87

def maxDepth (v : Variant) := min (40 - (layout v).base) (31 - (layout v).keccakLog)
def maxCount (v : Variant) := 2 ^ maxDepth v
abbrev validCount (v : Variant) (n : Nat) := 1 ≤ n ∧ n ≤ maxCount v
abbrev DepthOK (v : Variant) (p : Nat) := 4 ≤ p ∧ p ≤ maxDepth v

theorem count65 (n : Nat) : validCount .dsa65 n ↔ 1 ≤ n ∧ n ≤ 8388608 := Iff.rfl
theorem count87 (n : Nat) : validCount .dsa87 n ↔ 1 ≤ n ∧ n ≤ 4194304 := Iff.rfl

theorem count_depth (v : Variant) (n : Nat) :
    validCount v n ↔ 1 ≤ n ∧ DepthOK v (depth n) := by
  have low : 4 ≤ maxDepth v := by cases v <;> decide
  have := depth_ge n
  simp only [validCount, maxCount, DepthOK, depth_le_iff, low, this, true_and]

/-- All count-dependent dimension tests before the native level loop. -/
theorem native_preflight (v : Variant) (n : Nat) :
    validCount v n ↔ 1 ≤ n ∧ 17 + depth n ≤ 40 ∧
      11 ≤ depth n + (layout v).keccakLog ∧ depth n + (layout v).keccakLog ≤ 31 ∧
      depth n + (layout v).keccakLog + 6 ≤ 17 + depth n := by
  rw [count_depth]
  have := depth_ge n
  unfold DepthOK
  cases v
  · change (1 ≤ n ∧ 4 ≤ depth n ∧ depth n ≤ 23) ↔
      1 ≤ n ∧ 17 + depth n ≤ 40 ∧ 11 ≤ depth n + 8 ∧ depth n + 8 ≤ 31 ∧ depth n + 8 + 6 ≤ 17 + depth n
    omega
  · change (1 ≤ n ∧ 4 ≤ depth n ∧ depth n ≤ 22) ↔
      1 ≤ n ∧ 17 + depth n ≤ 40 ∧ 11 ≤ depth n + 9 ∧ depth n + 9 ≤ 31 ∧ depth n + 9 + 6 ≤ 17 + depth n
    omega

/-- Intersect both limits before entering the stack-only selector. -/
def preflight (v : Variant) (n : Nat) : Option (Schedule (depth n)) :=
  if validCount v n then Profiles.select v n else none

theorem preflight_eq (v : Variant) {n : Nat} (ok : validCount v n) :
    preflight v n = some (Profiles.schedule v (depth n)) := by
  obtain ⟨hn,cap,_⟩ := (native_preflight v n).mp ok
  rw [preflight, ite_eq_left ok]
  exact (Profiles.selected ..).mpr ⟨hn, ((Profiles.allowed_iff n).mp ⟨hn,cap⟩).2, rfl⟩

theorem admitted (v : Variant) (n : Nat) :
    (preflight v n).isSome = true ↔ validCount v n := by
  by_cases ok : validCount v n
  · rw [preflight_eq v ok]
    exact iff_of_true rfl ok
  · simp [preflight, ok]

theorem preflight_checked {v : Variant} {n : Nat} {s : Schedule (depth n)}
    (ok : preflight v n = some s) :
    DepthOK v (depth n) ∧ 17 + depth n ≤ 40 ∧ Profiles.CheckedFor 17 (depth n) s ∧
    s = Profiles.schedule v (depth n) := by
  have h := (admitted v n).mp (by rw [ok]; rfl)
  have sel : Profiles.select v n = some s := by rwa [preflight, ite_eq_left h] at ok
  obtain ⟨_,cap,cert⟩ := Profiles.selected_checked v sel
  exact ⟨((count_depth v n).mp h).2,cap,cert,((Profiles.selected ..).mp sel).2.2⟩

theorem edges65 :
    (preflight .dsa65 8388608).isSome = true ∧ preflight .dsa65 8388609 = none ∧
    preflight .dsa65 0 = none := by
  exact ⟨(admitted ..).mpr (by decide),rfl,rfl⟩

theorem edges87 :
    (preflight .dsa87 4194304).isSome = true ∧ preflight .dsa87 4194305 = none ∧
    preflight .dsa87 0 = none := by
  exact ⟨(admitted ..).mpr (by decide),rfl,rfl⟩

def dispatch {α : Type} (v : Variant) (n : Nat)
    (next : Schedule (depth n) → VerifierProgram α) : VerifierProgram α :=
  match preflight v n with
  | none => fail
  | some s => next s

theorem reject_size {α : Type} {v : Variant} {n : Nat} (bad : n = 0 ∨ maxCount v < n)
    (next : Schedule (depth n) → VerifierProgram α) : dispatch v n next = .fail := by
  have hn : ¬validCount v n := by unfold validCount; omega
  rw [dispatch, preflight, ite_eq_right hn]

theorem stack_guard {α : Type} (v : Variant) (n : Nat)
    (next : Schedule (depth n) → VerifierProgram α) :
    (require (Profiles.allowed 17 n)).bind (fun _ => dispatch v n next) = dispatch v n next := by
  by_cases h : Profiles.allowed 17 n
  · rw [require, ite_eq_left h, ret_bind]
  · rw [Profiles.allowed_iff] at h
    have le : maxCount v ≤ 8388608 := by cases v <;> decide
    rw [Profiles.reject_size (by omega), reject_size (by omega)]

end MldsaGkr.Verifier.Sets
