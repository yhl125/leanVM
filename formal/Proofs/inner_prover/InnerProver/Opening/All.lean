import InnerProver.Opening.Levels
import InnerProver.Opening.Refine

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd LeanVM.Prover
open LeanVM.Protocol.Whir.Complete hiding ladderOK ladderOK_cons levelInv_next follows_levelsA

/-- Apply the frozen profile certificate at a count whose depth is exactly p. -/
theorem Opening.generated_checked (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) :
    Checked p (generated p) := by
  have hd : depth (2^p) = p := by
    have h16 : 16 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    rw [depth, Nat.nextPowerOfTwo_eq_self ⟨p, rfl⟩, Nat.max_eq_right h16, Nat.log2_two_pow]
  have hs : Checked (depth (2^p)) (generated (depth (2^p))) :=
    (profile _ (Nat.two_pow_pos p) (by rw [hd]; omega)).property
  rwa [hd] at hs

private theorem ladder_of_geometry (ls : List MldsaGkr.Level) {first : Bool} {mu rate : Nat}
    (hmu : mu ≤ 40) (h : geometry first mu rate ls = true) :
    ladderOK mu (ls.map levelConfig) = true := by
  induction ls generalizing first mu rate with
  | nil => contradiction
  | cons v rest ih =>
    obtain ⟨k, r, f, a, t, e, s⟩ := v
    simp only [geometry, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : mu = k + f := h.1.1.2.1
    have hf : f ≤ mu := by omega
    cases rest with
    | nil => simp [ladderOK, levelConfig, hf, hmu]
    | cons l ls =>
      have ht := h.2
      split at ht
      · contradiction
      · have tail := ih (by omega : k ≤ 40) ht
        simpa only [List.map_cons, ladderOK, levelConfig, hf, hmu, decide_true, Bool.true_and,
          show mu - f = k by omega] using tail

theorem opening_ladder (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) :
    ladderOK (16+p) (config (generated p)) = true :=
  ladder_of_geometry _ (by omega) ((Bool.and_eq_true _ _).mp (Opening.generated_checked p lo hi)).1

/-- The input commitment retains all 64 words. RowShaped certifies that the reader
can restore its first 21 words from zeros when the proof carries just the last 43. -/
theorem opening_complete (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) (q : Column (16+p))
    (hroot : RowShaped 64 43 (stackWord (16+p) 1 q)) (claims : List StackClaim)
    (hlen : claims.length ≤ maxStackedClaims)
    (hholds : ∀ c ∈ claims, StackClaim.Holds (16+p) c q)
    (hml : ∀ c ∈ claims, IsMultilinearFn (16+p) c.1) :
    Follows (fun _ _ _ => True) (openingScript p q.values.toArray claims)
      (plainOpening (generated p) claims) [stackCommit (16+p) 1 q] := by
  -- Initialize the invariant as in LeanVM/Protocol/Whir/Complete/OpeningProof.lean,
  -- openingComplete, using the checked header in place of the stock ladder.
  have hok := opening_ladder p lo hi
  obtain ⟨⟨fold, rate, queries⟩, rest, hc, rfl, rfl⟩ :=
    root_geometry (Opening.generated_checked p lo hi)
  have hμ6 : laneBits ≤ 16+p := Nat.le_trans (by decide) (Nat.le_add_right 16 p)
  rw [hc] at hok
  rw [openingScript_eq]
  simp only [openingSpec, plainOpening, VerifierProgram.bind_eq, require_bind_of (stackedOk_of hlen),
    Script.bind_eq, hc, List.head?_cons, Option.map_some, Option.getD_some]
  refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
  rintro cs c _ ⟨rfl, rfl⟩
  set scales := powers c claims.length
  have hst : (stackTable (16+p) q).toArray.size = 2 ^ laneBits * 2 ^ ((16+p) - laneBits) := by
    simp [← pow_add, Nat.add_sub_cancel' hμ6]
  have hbs : (basisTable (16+p) scales claims).toArray.size = 2 ^ laneBits * 2 ^ ((16+p) - laneBits) := by
    simp [basisTable, ← pow_add, Nat.add_sub_cancel' hμ6]
  refine follows_levelsA (16+p) laneBits _ (⟨laneBits, 1, queries⟩ :: rest) 0 (16+p) _ _ _ _
    (stackWord (16+p) 1 q) (2 ^ laneBits) hok rfl ?_
  intro level hl
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl
  subst hl
  refine ⟨rfl, hbs, hst, ?_, ?_, ?_, ?_⟩
  · rw [dot_values_eq_dot hμ6 q scales claims hholds]
  · simp only [List.length_nil]; omega
  · intro x hx
    simp only [runW, List.nil_append, List.foldl_nil]
    simp only at hx
    rw [multilinearEval_basisTable hμ6 scales claims hml x (by rw [hx]; omega)]
    rfl
  · intro i hi
    simp only [lanesOfV, ite_true]
    refine ⟨by rw [List.length_map, List.length_reverse]; exact hroot.wellShaped i, ?_⟩
    rw [readRow_stackWord hμ6 q hi]
    exact (laneCodes_eq ((16+p) - laneBits) laneBits (stackTable (16+p) q)
      (by simp [← pow_add, Nat.sub_add_cancel hμ6]) i).2

end MldsaGkr.Prover
