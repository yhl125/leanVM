import InnerProver.Rpm.Trial

namespace MldsaGkr.Prover.RpmProof
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Whir.Complete LeanVM.RpmVcv
open OracleComp OracleSpec Root
open Coins (Recorded tape anyZero)
open scoped ENNReal

-- The reader may make further calls to the very same cache. It cannot
-- change the attempt, so projecting the event back to the tape costs nothing.
private theorem project (p : Nat) (d : Digest256) (P : VerifierProgram Bool) (S : Strategy)
    (e : Attempt → Prop) (b : Recorded → Prop) (imp : ∀ r, e (classify p r) → b r) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle (exchange p d P S)).run ∅}[e z.1.1] ≤
      Pr{let z ← (simulateQ KeccakCalls.randomOracle (tape d P S referenceFuel)).run ∅}[b z.1] := by
  rw [exchange, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_prEvent_of_support _ _ _ _ fun z _ hz => ?_
  rw [simulateQ_map, StateT.run_map, prEvent_map]
  exact prEvent_eq_zero_of_forall_not _ _ fun _ h => hz (imp z.1 h)

private theorem fuel_imp (p : Nat) (r : Recorded) (h : classify p r = .error .fuel) :
    r.1 = none := by
  unfold classify at h
  split at h
  · assumption
  · split at h <;> cases h

private theorem coord_imp (p : Nat) (r : Recorded) (h : classify p r = .error .coordinate) :
    anyZero (Families.indices p (offset p)) r := by
  unfold classify at h
  split at h
  · cases h
  · split at h
    · rename_i hf
      simpa only [flag,List.any_eq_true,beq_iff_eq,anyZero,Coins.zeroAt] using hf
    · contradiction

attribute [local irreducible] exchange tape flag

theorem trial_bounds (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    let p := depth n
    let G := trial Rpm.queryPermutation n D (attempt Rpm.queryPermutation n D g referenceFuel)
    let prob := fun e => ENNReal.ofReal (Rpm.Pr (Rpm.run G) e)
    let fuel := ((generated p).levels.length : ℝ≥0∞) * missProb 17 ^ (2^24)
    let coord := ((37*p + 114 : ℕ) : ℝ≥0∞) / 2^192
    let gap := ((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + rpmError (2^160)
    G.QueryCostAtMost Rpm.permutationCallCost (2^85) ∧
    prob (fun z => z.1 = .error .fuel) ≤ fuel + gap ∧
    prob (fun z => z.1 = .error .coordinate) ≤ coord + gap ∧
    prob (fun z => z.2 = false ∧ z.1 ≠ .error .fuel ∧ z.1 ≠ .error .coordinate) = 0 ∧
    prob (fun z => z.2 = false) ≤ fuel + coord + gap := by
  intro p G prob fuel coord gap
  let d := Verifier.pinDigest D
  let P := program n D
  let S := Strategy.ofScript (body n D (canonical n g)) 0
  let X := exchange p d P S
  let ix := Families.indices p (offset p)
  have tag := (sizeGuard_iff n).mpr ⟨lo,hi⟩
  have hp := (depth_le_iff n 24).mpr ⟨by decide,hi⟩
  have hs := Coins.script_shape (follows_body n lo hi D g hg)
  have he : G = simulateQ (calls Rpm.queryPermutation) X :=
    (simulate_exchange Rpm.queryPermutation n lo hi D g hg).symm
  obtain ⟨hd,hw⟩ := exchange_resources tag d S hs
  have bound (e : Attempt → Prop) (b : Recorded → Prop) (imp : ∀ r, e (classify p r) → b r) :
      prob (fun z => e z.1) ≤
        Pr{let z ← (simulateQ KeccakCalls.randomOracle (tape d P S referenceFuel)).run ∅}[b z.1] +
          rpmError (2^160) := by
    unfold prob
    rw [he]
    exact (public_transfer X hd (hw.mono (by decide)) _).trans
      (add_le_add (project p d P S e b imp) le_rfl)
  have len : ix.length = 37*p+114 := Families.indices_length _ (depth_ge n) _
  have levels : (generated p).levels.length = 3 + depth n / 4 := Coins.levels_eq (depth_ge n) hp
  have stop := failure_cases n lo hi D g hg
  refine ⟨he.symm ▸ public_cost X _ hw, ?_, ?_, ?_, ?_⟩
  · refine (bound (· = .error .fuel) (fun r => r.1 = none) (fuel_imp p)).trans ?_
    unfold fuel gap
    rw [levels]
    exact add_le_add (Coins.rom_tape_fuel tag d S) le_add_self
  · refine (bound (· = .error .coordinate) (anyZero ix) (coord_imp p)).trans ?_
    unfold coord gap
    rw [← add_assoc, ← len]
    exact add_le_add (Coins.rom_draws tag d S ix) le_rfl
  · unfold prob
    rw [Rpm.Pr_run]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_
    exact (stop z hz h.1).elim h.2.1 h.2.2
  · have joint : prob (fun z => z.2 = false) ≤
        prob (fun z => z.1 = .error .fuel ∨ z.1 = .error .coordinate) := by
      unfold prob
      rw [Rpm.Pr_run,Rpm.Pr_run]
      exact prEvent_mono_of_support _ _ _ stop
    refine joint.trans ((bound (fun a => a = .error .fuel ∨ a = .error .coordinate)
      (fun r => r.1 = none ∨ anyZero ix r)
      (fun r h => h.imp (fuel_imp p r) (coord_imp p r))).trans ?_)
    unfold fuel coord gap
    rw [levels, ← len, ← add_assoc]
    exact add_le_add (Coins.rom_joint tag d S ix) le_rfl

end MldsaGkr.Prover.RpmProof
