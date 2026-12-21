import MldsaGkr.Soundness.SetsFull.EveryN
import MldsaGkr.Soundness.FixedTable

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Bridge.StatementTree (Count)
open Proof.Interactive (accBad)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound OracleComp OracleSpec
open scoped ENNReal
variable (p : Params) (hp : Wide p)

theorem reference_size (n : Count) : validSize n.val n.depth = true :=
  (validSize_iff ..).mpr ⟨⟨n.positive,n.bounded⟩,rfl⟩

theorem reference_tag (n : Count) : Verifier.Sets.validCount (variant p hp) n.val :=
  (SetsRom.fixed_table_depth p hp (reference_size n)).1

theorem reference_family (n : Count) :
    SetsRom.familyVerifier p hp n.val = Proof.Rom.Sets.familyVerifier p hp n.val n.depth :=
  (Proof.Rom.Sets.fixed_family p hp (reference_size n)).symm

noncomputable def referenceCert (n : Count) (x : Verifier.Digest) :
    CertG (Verifier.Sets.innerProgram (variant p hp) n.val n.depth x) (SetsRom.TraceGood p hp n.val x) :=
  (SetsRom.fixed_table_program p hp (reference_size n) x) ▸ cert p hp n.val x

theorem fixed_table_discount (n : Count) (x : Verifier.Digest) (h : List Ev) :
    2⁻¹ ^ min (grindBits h) 64 * (referenceCert p hp n x).ε h ≤ SetsRom.ε p hp n.val := by
  rw [referenceCert,cert_error_cast]
  exact group_discount p hp (reference_tag p hp n) x h

def fixedGoals (n : Count) :=
  [Verifier.Sets.innerGoodRun (variant p hp) n, Verifier.Sets.goodCand (variant p hp) n.val]

theorem goals_eq (n : Count) :
    fixedGoals p hp n = [SetsRom.TraceGood p hp n.val,SetsRom.GoodCand p hp n.val] := by
  have eq : Verifier.Sets.innerGoodRun (variant p hp) n = SetsRom.TraceGood p hp n.val :=
    funext fun x => funext fun h => propext (Verifier.Sets.fixed_table_history _ n x h).symm
  rw [fixedGoals,eq]

noncomputable def deployedEvent (n d : Nat) (G : Verifier.Digest → List Ev → Prop)
    (z : (((Verifier.Digest × Proof) × Bool) × Log)) :=
  z.1.2 = true ∧ (Fail (Proof.Rom.Sets.innerSeeds p hp n d) z.2 ∨
    Proof.Rom.Sets.replay p hp n d z.1.1 z.2 ≠ some true ∨
    ¬ G z.1.1.1 (Proof.Rom.Sets.history p hp n d z.1.1 z.2))

theorem reference_event (n : Count) (G) :
    SetsRom.acceptAndBadAt p hp n.val G = deployedEvent p hp n.val n.depth G := by
  funext z
  obtain ⟨run,hist⟩ := SetsRom.fixed_replay p hp (reference_size n) z.1.1 z.2
  rw [SetsRom.acceptAndBadAt,run,hist]
  rfl

theorem fixed_table_rom_reference (n : Count) (A : OracleComp KeccakCalls (Verifier.Digest × Proof))
    (QA : Nat) (hA : IsTotalQueryBound A QA) :
    ∀ G ∈ fixedGoals p hp n, SetsRom.PrFullLog A (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)
      (deployedEvent p hp n.val n.depth G) ≤ fullLogBound p hp n.val QA := by
  rw [goals_eq,← reference_family]
  intro G mem
  rw [← reference_event]
  exact rom_full_log p hp (reference_tag p hp n) A QA hA G mem

end MldsaGkr.Soundness.SetsFull
