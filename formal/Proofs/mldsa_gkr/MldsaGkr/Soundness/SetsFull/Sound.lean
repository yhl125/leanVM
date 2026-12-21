import MldsaGkr.Soundness.SetsFull.CensusTotal

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p) {n : Nat}

theorem group_discount (ok : Verifier.Sets.validCount (variant p hp) n) (x) (h : List Ev) :
    2⁻¹ ^ min (grindBits h) 64 * (cert p hp n x).ε h ≤ SetsRom.ε p hp n := by
  by_cases group : groupAt (SetsRom.program p hp n x) h
  · obtain ⟨reach,boundary,q,after,starts⟩ := group
    obtain ⟨_,row,_,_,mem,bits,_,price,_⟩ := aligned_group p hp ok reach boundary after starts
    rw [←bits]
    exact (mul_le_mul_right price _).trans (occurrence_discount p hp ok mem)
  · rw [cert,dite_eq_left ok]
    simp only [onGroups,ite_eq_right group,mul_zero,zero_le]

noncomputable def fullLogBound (n QA : Nat) : ℝ≥0∞ :=
  let T := QA + SetsRom.QV p hp (depth n)
  T * (SetsRom.ε p hp n + ((5*T : Nat) : ℝ≥0∞) / 2^256)

theorem rom_full_log (ok : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    ∀ G ∈ [SetsRom.TraceGood p hp n, SetsRom.GoodCand p hp n],
      SetsRom.PrFullLog A (SetsRom.familyVerifier p hp n) (SetsRom.acceptAndBadAt p hp n G) ≤
        fullLogBound p hp n QA := by
  intro G mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact SetsRom.rom_of_certificate p hp ok _ (cert p hp n) (cert_start p hp ok) _
      (group_discount p hp ok) A QA hA
  · exact SetsRom.rom_of_certificate p hp ok _ (candidateCert p hp ok) (cert_start p hp ok) _
      (group_discount p hp ok) A QA hA

end MldsaGkr.Soundness.SetsFull
