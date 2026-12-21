import MldsaGkr.Profiles.Data
import MldsaGkr.Size

namespace MldsaGkr.Profiles
open LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Params
open LeanVM.Parameters

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def layout (x : Variant) := (data x).layout

def row (x : Variant) (p : Nat) : Row :=
  ((data x).rows[p-4]?).getD ⟨[],[],[],[],[],[],[],0,0,0,(0,0,0),0,0⟩

def schedule (x : Variant) (p : Nat) : Schedule p := ⟨(row x p).levels⟩

def CheckedFor (base p : Nat) (s : Schedule p) : Prop :=
  check true (base+p) 1 s.levels = true

theorem checked_44 (p : Nat) (s : Schedule p) : Checked p s = CheckedFor 16 p s := rfl

theorem dimensions (x : Variant) :
    let a := layout x
    a.words = (a.bits + 63) / 64 ∧ a.base = LeanVM.log2Ceil a.words ∧
    a.base = 17 ∧ a.words ≤ 2^a.base ∧ a.live + a.zeros = 64 ∧ a.zeros < 32 ∧
    (data x).rows.length = 20 := by
  cases x <;> decide +kernel

theorem in_range {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) : p ∈ List.range' 4 20 :=
  List.mem_range'.mpr ⟨p-4, by omega, by omega⟩

/-- The old ladder at the same total log provides a second source for all seven fields. -/
theorem checked (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) :
    CheckedFor 17 p (schedule x p) ∧
    (schedule x p).levels = (generated (p+1)).levels := by
  constructor
  · have all : (List.range' 4 20).all (fun i =>
        check true (17+i) 1 (schedule x i).levels) = true := by
      cases x <;> decide +kernel
    exact List.all_eq_true.mp all p (in_range lo hi)
  · cases x <;> interval_cases p <;> rfl

def StockFacts (x : Variant) (p : Nat) : Prop :=
    let cfg := config (schedule x p)
    Whir.ladder (17+p) 1 = (if p ≤ 13 then some cfg else none) ∧
    (p ≤ 13 → chainChecks (17+p) (certsOf (17+p) 1) cfg = true)

theorem stock (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) : StockFacts x p := by
  have eq : config (schedule x p) = config (generated (p+1)) :=
    congrArg (List.map levelConfig) (checked x lo hi).2
  dsimp only [StockFacts]
  rw [eq, show 17+p = 16+(p+1) by omega]
  by_cases h : p ≤ 13
  · rw [ite_eq_left h]
    exact ⟨config_matches_stock_ladder (by omega) (by omega),
      fun _ => (stock_certificates (by omega) (by omega)).2⟩
  · have bad : ¬Whir.Admissible (16+(p+1)) 1 := by
      unfold Whir.Admissible Whir.maxLogStack
      omega
    delta Whir.ladder
    simp [bad, h]

abbrev allowed (base n : Nat) := 1 ≤ n ∧ base + depth n ≤ 40

theorem allowed_44 (n : Nat) : validCount n = allowed 16 n := by
  unfold validCount allowed
  apply propext
  omega

theorem depth_exact (n : Nat) : depth n = max 4 (Nat.clog 2 n) := by
  apply eq_of_forall_ge_iff
  intro k
  rw [depth_le_iff, max_le_iff, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

theorem allowed_iff (n : Nat) : allowed 17 n ↔ 1 ≤ n ∧ n ≤ 8388608 := by
  have := depth_le_iff n 23
  unfold allowed
  omega

def select (x : Variant) (n : Nat) : Option (Schedule (depth n)) :=
  if allowed 17 n then some (schedule x (depth n)) else none

theorem selected (x : Variant) (n : Nat) (s : Schedule (depth n)) :
    select x n = some s ↔ 1 ≤ n ∧ n ≤ 8388608 ∧ s = schedule x (depth n) := by
  unfold select
  split <;> rename_i h <;> rw [allowed_iff] at h
  · simp [h.1,h.2,eq_comm]
  · simp
    omega

theorem selected_checked (x : Variant) {n : Nat} {s : Schedule (depth n)}
    (h : select x n = some s) :
    4 ≤ depth n ∧ 17 + depth n ≤ 40 ∧ CheckedFor 17 (depth n) s := by
  obtain ⟨a,b,rfl⟩ := (selected x n s).mp h
  have tag := ((allowed_iff n).mpr ⟨a,b⟩).2
  exact ⟨depth_ge n, tag, (checked x (depth_ge n) (by omega)).1⟩

theorem rejected (x : Variant) (n : Nat) : select x n = none ↔ n = 0 ∨ 8388608 < n := by
  simp only [select, ite_eq_right_iff, reduceCtorEq, imp_false, allowed_iff]
  omega

theorem reject_size {α : Type} {n : Nat} (h : n = 0 ∨ 8388608 < n)
    (rest : Unit → VerifierProgram α) :
    (VerifierProgram.require (allowed 17 n)).bind rest = .fail := by
  have bad : ¬allowed 17 n := by rw [allowed_iff]; omega
  simp [VerifierProgram.require, bad, VerifierProgram.bind]

end MldsaGkr.Profiles
