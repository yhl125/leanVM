import MldsaGkr.Soundness.CensusTotal

namespace MldsaGkr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

theorem group_discount (n : Nat) (_hn : 1 ≤ n) (hh : Hdr n (depth n))
    (s : Schedule (depth n)) (hs : Checked (depth n) s) (d : Digest256) (h : List Ev) :
    2⁻¹ ^ min (grindBits h) 64 * (cert n s d).ε h ≤ ε s s.ℓ₀ := by
  by_cases group : (program n s d).Reachable h ∧ Boundary h ∧
      ∃ q, (program n s d).after h = some q ∧ MldsaGkr.Verifier.StartsGroup q
  · obtain ⟨reach,boundary,q,after,starts⟩ := group
    obtain ⟨_,row,_,_,mem,bits,_,price,_⟩ := aligned_group hh hs reach boundary after starts
    rw [←bits]
    exact (mul_le_mul_right price _).trans (Census.occurrence_discount (depth_ge n) hs mem)
  · exact (capped_discount (closedSpec n s d) (nonce_cap hs) (cert_uncapped hh hs) h).trans (fold_margin hs _)

section
local macro "acceptAndBad" : term => `(acceptAndBadAt $(Lean.mkIdent `n) $(Lean.mkIdent `s))

theorem rom_full_log (n : Nat) (hn : 1 ≤ n) (hh : Hdr n (depth n))
    (s : Schedule (depth n)) (hs : Checked (depth n) s)
    (A : OracleComp KeccakCalls (Digest256 × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    ∀ G ∈ [TraceGood n s, GoodCand n s],
      PrFullLog A (familyVerifier n s) (acceptAndBad G) ≤
        let T := QA + QV s
        T * (ε s s.ℓ₀ + 5 * T / 2^256) := by
  intro G mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] using
      rom_of_certificate n s hs (TraceGood n s) (cert n s) (fun _ => cert_start hh hs) _
        (group_discount n hn hh s hs) A QA hA
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] using
      rom_of_certificate n s hs (GoodCand n s) (candidateCert hs) (fun _ => cert_start hh hs) _
        (group_discount n hn hh s hs) A QA hA
end

#print axioms group_discount
#print axioms rom_full_log

end MldsaGkr
