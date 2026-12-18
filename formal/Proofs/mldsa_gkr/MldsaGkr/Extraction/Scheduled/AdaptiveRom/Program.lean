import MldsaGkr.Extraction.Scheduled.AdaptiveDefs

namespace MldsaGkr.Extraction.Scheduled.Adaptive
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Rom OracleComp VerifierProgram
open scoped ENNReal

abbrev Tag := Fin (2 ^ 24)
abbrev Output := Tag × Digest256 × Proof
abbrev count (i : Tag) := i.val + 1

theorem valid (i : Tag) : validCount (count i) :=
  (sizeGuard_iff _).mpr ⟨Nat.succ_pos _, i.isLt⟩

theorem cap (i : Tag) : depth (count i) ≤ 24 :=
  (depth_le_iff _ _).mpr ⟨by decide, i.isLt⟩

theorem checked (i : Tag) : Checked (depth (count i)) (generated (depth (count i))) :=
  (profile _ (valid i).1 (valid i).2).property

theorem schedule (i : Tag) : scheduleFor (count i) = generated (depth (count i)) :=
  ite_eq_left (valid i).2

/-- The index is zero based. An invalid encoding takes the count-one branch. -/
def selectTag (x : E) : Tag :=
  let n := x.c0.lane.toNat
  if h : 1 ≤ n ∧ n ≤ 2 ^ 24 ∧ x = eOfNat n then ⟨n - 1, by lia⟩ else 0

theorem selectTag_encode (i : Tag) : selectTag (eOfNat (count i)) = i := by
  have lo : 1 ≤ count i := Nat.succ_pos _
  have hi : count i ≤ 2 ^ 24 := i.isLt
  have word : (eOfNat (count i)).c0.lane.toNat = count i := by
    change count i % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (hi.trans_lt (by decide))
  dsimp only [selectTag]
  split
  · apply Fin.ext
    exact congrArg (· - 1) word
  · rename_i bad
    rw [word] at bad
    exact (bad ⟨lo, hi, rfl⟩).elim

def proofTag (π : Proof) : Tag :=
  match takeScalar π with
  | some (x, _) => selectTag x
  | none => 0

abbrev fixed (i : Tag) (d : Digest256) := program (count i) (scheduleFor (count i)) d

/-- The existing four-scalar test still sees the scalar that selected this branch. -/
def continuation (i : Tag) (d : Digest256) (x : E) : VerifierProgram Bool :=
  let n := count i
  let s := scheduleFor n
  .read fun y ↦ .read fun z ↦ .read fun w ↦ do
    require ([x, y, z, w] = [eOfNat n, eOfNat (depth n), 1, 1])
    root s
    let cs ← Verifier.reducedClaims n (depth n) d
    plainOpening s cs
    return true

theorem factor (i : Tag) (d : Digest256) : fixed i d = .read (continuation i d) := by
  rw [fixed, program_eq_verifier, Verifier.program]
  rw [require, ite_eq_left (valid i)]
  rfl

def combined (d : Digest256) : VerifierProgram Bool :=
  .read fun x ↦ continuation (selectTag x) d x

private theorem read_ret {k : E → VerifierProgram Bool} {h : List Ev}
    (ha : (read k).after h = some (.ret true)) :
    ∃ x t, (k x).after t = some (.ret true) := by
  rcases h with _ | ⟨e, t⟩
  · simp [after] at ha
  cases e <;> simp only [after, reduceCtorEq] at ha
  exact ⟨_, t, ha⟩

private theorem shape_first {i : Tag} {d : Digest256} {x : E} {h : List Ev}
    (ha : (continuation i d x).after h = some (.ret true)) : x = eOfNat (count i) := by
  unfold continuation at ha
  obtain ⟨y, _, hy⟩ := read_ret ha
  obtain ⟨z, _, hz⟩ := read_ret hy
  obtain ⟨w, t, hw⟩ := read_ret hz
  by_contra ne
  simp only [require, List.cons.injEq, ne, false_and, ↓reduceIte, bind_eq,
    VerifierProgram.bind] at hw
  cases t <;> simp [after] at hw

/-- Acceptance fixes both the proof bytes read first and the head of the extracted history. -/
theorem first_of_accept {i : Tag} {d : Digest256} {π : Proof}
    {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}
    (hv : Compile.Rom.verify H F (Proof.Rom.innerSeed d) (fixed i d) π = some true) :
    (∃ rest, takeScalar π = some (eOfNat (count i), rest)) ∧
    ∃ t, extractedHistory H F (Proof.Rom.innerSeed d) (fixed i d) π =
      .read (eOfNat (count i)) :: t := by
  rw [factor] at hv ⊢
  obtain ⟨seed, s, _, hx⟩ := xrun_of_verify hv
  simp only [xrun] at hx
  split at hx
  · rename_i x rest hxπ _
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨t, eq, ha, _⟩ := xrun_after _ _ _ _ _ hr
    obtain rfl := shape_first ha
    exact ⟨⟨rest, hxπ⟩, t, eq⟩
  · contradiction

/-- Equality as computations, also for partial oracles and missing proof bytes. -/
theorem verify_eq {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) (d : Digest256) (π : Proof) :
    Compile.Rom.verify H F (Proof.Rom.innerSeed d) (combined d) π =
      Compile.Rom.verify H F (Proof.Rom.innerSeed d) (fixed (proofTag π) d) π := by
  rw [factor, combined, Compile.Rom.verify, Compile.Rom.verify]
  congr 1
  funext seed
  cases hp : takeScalar π <;> simp only [proofTag, runProofWithHash, runWithHash, hp]

theorem history_eq (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (d : Digest256) (π : Proof) :
    extractedHistory H F (Proof.Rom.innerSeed d) (combined d) π =
      extractedHistory H F (Proof.Rom.innerSeed d) (fixed (proofTag π) d) π := by
  rw [factor, combined]
  cases hp : takeScalar π <;> simp only [proofTag, extractedHistory, extractedFrom, xrun, hp]

end MldsaGkr.Extraction.Scheduled.Adaptive
