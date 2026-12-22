import InnerProver.Rpm.Permutation
import InnerProver.Rpm.Replay

namespace MldsaGkr.Prover.RpmProof
open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Whir.Complete LeanVM.RpmVcv
open OracleComp OracleSpec Root
open Coins (Recorded tape readBack)

def classify (p : Nat) (r : Recorded) : Attempt :=
  match r.1 with
  | none => .error .fuel
  | some bs => if flag p r.2 then .error .coordinate else .ok bs

def exchange (p : Nat) (d : Digest256) (P : VerifierProgram Bool) (S : Strategy) :
    OracleComp KeccakCalls (Attempt × Bool) := do
  let r ← tape d P S referenceFuel
  let a := classify p r
  (a, ·) <$> readBack d P a.toOption

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)
    (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (D : D32) (g : WordStack n) (hg : Good n D g)

include lo hi hg in
private theorem attempt_eq :
    attempt F n D g referenceFuel =
      classify (depth n) <$> simulateQ (calls F) (tape (Verifier.pinDigest D) (program n D)
        (Strategy.ofScript (body n D (canonical n g)) 0) referenceFuel) := by
  have valid : ¬(n = 0 ∨ 2^24 < n) := by omega
  rw [attempt,ite_eq_right valid,Coins.simulate_tape,map_bind]
  change (F _ >>= _) = (F _ >>= _)
  congr 1
  funext seed
  rw [replay_marked _ _ _ _ _ _ _ (body_origin n lo hi D g hg) (follows_body n lo hi D g hg),
    bind_map_left,← bind_pure_comp]
  congr 1
  funext r
  rcases r with ⟨_ | bs, xs⟩
  · rfl
  · simp only [Option.map_some, classify]
    cases flag (depth n) xs <;> rfl

private theorem read_eq (o : Option Wire) :
    simulateQ (calls F) (readBack (Verifier.pinDigest D) (program n D) o) =
      match o with
      | none => pure false
      | some bs => V F n D bs := by
  cases o with
  | none => rfl
  | some bs =>
    simp only [readBack,verifierComp,verify,simulateQ_bind,simulateQ_queryF,
      simulateQ_runProof,Proof.Rom.innerSeed,Seed.run,Seed.hsRun,pure_bind]
    rfl

include lo hi hg in
theorem simulate_exchange :
    simulateQ (calls F) (exchange (depth n) (Verifier.pinDigest D) (program n D)
      (Strategy.ofScript (body n D (canonical n g)) 0)) =
    trial F n D (attempt F n D g referenceFuel) := by
  rw [exchange,simulateQ_bind,trial,attempt_eq F n lo hi D g hg,bind_map_left]
  congr 1
  funext r
  rw [simulateQ_map,read_eq]
  cases (classify (depth n) r).toOption <;> simp only [bind_pure_comp]

end

-- The flag only removes the reader on a coordinate stop. Induction on the
-- query tree preserves the budget even on paths with inconsistent answers.
private theorem guarded_cost (p : Nat) (d : Digest256) (P : VerifierProgram Bool)
    (X : OracleComp KeccakCalls Recorded) (q : Nat)
    (hw : Common.QueryCostAtMost (X >>= fun r => readBack d P r.1) hashBlocks q) :
    Common.QueryCostAtMost (X >>= fun r =>
      (classify p r, ·) <$> readBack d P (classify p r).toOption) hashBlocks q := by
  induction X using OracleComp.inductionOn generalizing q with
  | pure r =>
    rw [pure_bind] at hw ⊢
    apply Common.isWeightBound_map
    rcases r with ⟨_ | bs,xs⟩
    · exact hw
    · simp only [classify]
      split
      · trivial
      · exact hw
  | query_bind t k ih =>
    rw [bind_assoc,Common.isWeightBound_query_bind_iff] at hw ⊢
    exact ⟨hw.1,fun u => ih u _ (hw.2 u)⟩

attribute [local irreducible] DuplexP DuplexVm in
theorem exchange_resources {n : Nat} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal) :
    let P := Verifier.program n (generated (depth n)) d
    let X := exchange (depth n) d P S
    DuplexVm X [] ∧ Common.QueryCostAtMost X hashBlocks (2^85) := by
  intro P X
  obtain ⟨hd,_,hw⟩ := Coins.tape_resources tag d S hs
  refine ⟨?_,guarded_cost _ _ _ _ _ hw⟩
  unfold X exchange
  apply DuplexVm.bind hd
  intro r
  rw [← bind_pure_comp]
  refine DuplexVm.bind ?_ (fun _ => ?_)
  · cases (classify (depth n) r).toOption with
    | none => exact (duplexVm_iff_duplexP _ _).mpr (duplexP_pure trivial)
    | some bs =>
      rw [duplexVm_iff_duplexP]
      exact (Extraction.duplexP_innerSeed d []).bind fun _ _ hs' => duplexP_runProof _ hs' _
  · exact (duplexVm_iff_duplexP _ _).mpr (duplexP_pure trivial)

private theorem classified (p : Nat) (r : Recorded) :
    classify p r = .error .fuel ∨ classify p r = .error .coordinate ∨
      ∃ bs, classify p r = .ok bs := by
  rcases r with ⟨_ | bs,xs⟩
  · exact Or.inl rfl
  · simp only [classify]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨bs,rfl⟩)

-- A support argument in the actual permutation model. No transfer error
-- is needed to exclude rejection of produced bytes.
theorem failure_cases (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (D : D32)
    (g : WordStack n) (hg : Good n D g) (z : Attempt × Bool)
    (hz : z ∈ support (Common.runWithRandomPermutation (Rpm.toOracleComp
      (trial Rpm.queryPermutation n D (attempt Rpm.queryPermutation n D g referenceFuel)))))
    (bad : z.2 = false) : z.1 = .error .fuel ∨ z.1 = .error .coordinate := by
  rw [← simulate_exchange Rpm.queryPermutation n lo hi D g hg] at hz
  obtain ⟨F,hF⟩ := public_replay _ _ hz
  rw [simulate_exchange (m := Id) F n lo hi D g hg] at hF
  let a : Attempt := attempt (m := Id) F n D g referenceFuel
  have fst (a' : Attempt) : (trial (m := Id) F n D a').1 = a' := by
    rcases a' with _ | _ <;> rfl
  have first : a = z.1 := (fst a).symm.trans (congrArg Prod.fst hF)
  have casesA : a = .error .fuel ∨ a = .error .coordinate ∨ ∃ bs, a = .ok bs := by
    unfold a
    rw [attempt_eq (m := Id) F n lo hi D g hg]
    exact classified _ _
  rw [← first]
  rcases casesA with h | h | ⟨bs,h⟩
  · exact Or.inl h
  · exact Or.inr h
  have ok := bytes_accepted F n lo hi D g hg referenceFuel bs (congrArg Except.toOption h)
  have reject : (trial (m := Id) F n D a).2 = false := (congrArg Prod.snd hF).trans bad
  rw [h] at reject
  exact Bool.noConfusion (ok.symm.trans reject)

end MldsaGkr.Prover.RpmProof
