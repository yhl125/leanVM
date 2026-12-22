import LeanVM.Protocol.Whir.Complete.Levels
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Prover.Mle
import LeanVM.Prover.Ntt

/-!
Local copies of `ladderOK`, `ladderOK_cons`, `levelInv_next` and `follows_levelsA`
from LeanVM/Protocol/Whir/Complete/Levels.lean. Only the stack
bound grows to 40. The scripts, invariant and encoding results are upstream's.
-/

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir LeanVM.Prover LeanVM.Prover.Enc Finset
open LeanVM.Protocol.Whir.Complete hiding ladderOK ladderOK_cons levelInv_next follows_levelsA

/-- The ladder's arithmetic the honest levels use: each level folds at most its variables, on
stacks of at most `40` variables. -/
def ladderOK : ℕ → List Whir.Level → Bool
  | _, [] => false
  | mu, [level] => decide (level.fold ≤ mu) && decide (mu ≤ 40)
  | mu, level :: next :: rest => decide (level.fold ≤ mu) && decide (mu ≤ 40) &&
      ladderOK (mu - level.fold) (next :: rest)

theorem ladderOK_cons {mu : ℕ} {l : Whir.Level} {r : List Whir.Level} (h : ladderOK mu (l :: r) = true) :
    l.fold ≤ mu ∧ mu ≤ 40 := by
  cases r with
  | nil => simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  | cons n r =>
    simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- **The next level's invariant** after gluing the level's claims. -/
theorem levelInv_next {μ lf : ℕ} {B : List E → E} {κ ℓ' R' : ℕ} (hℓ' : ℓ' ≤ κ) (hκ : κ ≤ 40)
    {sv' : WhirState} {p w' : Array E} (hp' : p.size = 2 ^ κ) (hw' : w'.size = 2 ^ κ)
    (hclaim : sv'.claim = dot w'.toList p.toList) (hlen : sv'.alphas.length + κ = μ)
    (hW : ∀ x, x.length = κ → runW B lf sv' x = multilinearEval w'.toList x)
    (z : List E) (hz : z.length = κ) (lam : E) (qs : List ℕ) (b : E)
    (hb : b = dot (queryTableA κ qs (powers lam qs.length)).toList p.toList)
    (rowOf : ℕ → List E)
    (hrow : ∀ q < 2 ^ (κ - ℓ' + R'), rowOf q = laneCodes (κ - ℓ') ℓ' p.toList q) :
    LevelInv μ lf B (κ - ℓ') ℓ' (2 ^ (κ - ℓ' + R')) rowOf
      (glueLevel sv' lam κ z (dotA p (eqTable z)) qs (powers lam qs.length) b)
      (glueTablesA lam w' [eqTable z, queryTableA κ qs (powers lam qs.length)]) p := by
  have hsplit : 2 ^ κ = 2 ^ ℓ' * 2 ^ (κ - ℓ') := by rw [← pow_add, Nat.add_sub_cancel' hℓ']
  have he₁ : (eqTable z).size = 2 ^ κ := by rw [size_eqTable, hz]
  have hT := size_queryTableA (by omega : κ ≤ 64) qs (powers lam qs.length)
  have hgsz := size_glued lam w' (eqTable z) (queryTableA κ qs (powers lam qs.length))
    (by rw [hw', he₁]) (by rw [hw', hT])
  refine ⟨by rw [hgsz, hw', hsplit], by rw [hp', hsplit], ?_, ?_, ?_, ?_⟩
  · have hy : dotA p (eqTable z) = dot (eqTable z).toList p.toList := by
      rw [dotA, sumRange_eq, dot_eq_sum _ _ (by simp [he₁, hp']), hp', he₁, min_self]
      simp only [Array.length_toList, he₁]
      exact sum_congr rfl fun i _ ↦ by rw [Enc.array_getD_toList, Enc.array_getD_toList, mul_comm]
    rw [glueLevel_eq, dot_glued lam w' _ _ (by rw [hw', he₁]) (by rw [hw', hT]), hclaim, hb, hy]
  · rw [glueLevel_eq]; simp only; omega
  · intro x hx
    rw [runW_glue, hW x (by omega), mle_glued lam w' _ _ (by rw [hw', he₁]) (by rw [hw', hT]),
      mle_eqTable z x (by omega), mle_queryTableA (by omega) qs _ x (by omega)]
  · intro q hq
    rw [hrow q hq]
    have h := laneCodes_eq (κ - ℓ') ℓ' p.toList (by simp [hp', hsplit, mul_comm]) q
    refine ⟨h.1, fun l hl ↦ ?_⟩
    rw [h.2 l hl, Array.toArray_toList]

/-- **The honest levels follow the verifier's.** -/
theorem follows_levelsA (μ lf : ℕ) (B : List E → E) :
    ∀ (levels : List Whir.Level) (index mu : ℕ) (w p : Array E) (sv : WhirState) (cs : Commits)
      (word : Word) (width : ℕ), ladderOK mu levels = true → cs.length = index + 1 →
      (∀ level ∈ levels.head?, cs[index]? = some (mu - level.fold + level.logInvRate, width, word) ∧
        LevelInv μ lf B (mu - level.fold) level.fold (2 ^ (mu - level.fold + level.logInvRate))
          (fun q ↦ lanesOfV index (word q)) sv w p) →
      Follows (fun _ _ _ ↦ True) (levelsA mu levels w p) (whirLevels μ lf B index levels sv) cs
  | [], _, _, _, _, _, _, _, _, hok, _, _ => by simp [ladderOK] at hok
  | level :: rest, index, mu, w, p, sv, cs, word, width, hok, hcs, hpre => by
    obtain ⟨hcsi, hI⟩ := hpre level rfl
    obtain ⟨hw, hp, hclaim, hlen, hW, hrows⟩ := hI
    obtain ⟨h1, h40⟩ := ladderOK_cons hok
    set κ := mu - level.fold with hκ
    unfold levelsA whirLevels
    simp only [Script.bind_eq, VerifierProgram.bind_eq, foldRoundsA, Script.bind_assoc,
      Script.ret_bind]
    rw [hclaim]
    refine Follows.bind (fun cs₁ ⟨αs, tables⟩ ⟨αs', claim'⟩ h ↦ ?_) _ _ _
      (follows_prodSumcheck cs level.fold (2 ^ κ) w p hw hp)
    simp only at h
    obtain ⟨hc, rfl, hl, rfl, rfl⟩ := h
    subst cs₁
    set w' := foldAllA αs w with hw'def
    set p' := foldAllA αs p with hp'def
    have hw' : w'.size = 2 ^ κ := size_foldAllA αs w _ (by rw [hl]; exact hw)
    have hp' : p'.size = 2 ^ κ := size_foldAllA αs p _ (by rw [hl]; exact hp)
    have hmu : μ - (sv.alphas ++ αs).length = κ := by simp only [List.length_append]; omega
    simp only [hmu]
    have hW' : ∀ x, x.length = κ →
        runW B lf { sv with claim := dot w'.toList p'.toList, alphas := sv.alphas ++ αs } x =
          multilinearEval w'.toList x := fun x hx ↦ by
      rw [runW_append, hW (αs ++ x) (by simp [hl, hx]; omega), multilinearEval_eq_foldAll,
        multilinearEval_eq_foldAll, foldAll_append, hw'def, toList_foldAllA]
    have hrow0 : ∀ q < 2 ^ (κ + level.logInvRate),
        foldRow (lanesOfV index (word q)) αs = laneVal p' 0 0 (K.ofBits q) := by
      intro q hq
      obtain ⟨hl1, hv⟩ := hrows q hq
      exact foldRow_laneVal _ αs p _ (2 ^ κ) (by rw [hp, hl, mul_comm]) (by rw [hl1, hl])
        (by rw [hl]; exact hv)
    have hans : ∀ qs : List ℕ, (∀ q ∈ qs, q < 2 ^ (κ + level.logInvRate)) →
        answerOf cs index qs = some (qs.map word) := by
      intro qs hqs
      rw [answerOf, hcsi, Option.map_some]
      exact congrArg some (List.map_congr_left fun q hq ↦ by
        simp only; rw [Nat.mod_eq_of_lt (hqs q hq)])
    cases rest with
    | nil =>
      dsimp only
      have hplen : p'.toList.length = 2 ^ κ := by simp [hp']
      rw [← hplen]
      refine Follows.bind (fun cs₂ _ folded h ↦ ?_) _ _ _ (Follows.sendList_readN cs p'.toList)
      obtain ⟨rfl, rfl⟩ := h
      refine Follows.bind (fun cs₃ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs₂)
      subst h
      refine Follows.bind (fun cs₄ _ queries h ↦ ?_) _ _ _ (follows_sampleQueries _ _ cs₃)
      obtain ⟨rfl, rfl, hq⟩ := h
      refine Follows.bind (fun cs₅ _ words h ↦ ?_) _ _ _ (Follows.queryS_queryP (hans _ hq)
        fun c hc ↦ by rw [hcsi] at hc; obtain rfl := Option.some.inj hc; exact hq)
      obtain ⟨rfl, -, rfl⟩ := h
      rw [require_bind_of]
      · refine Follows.bind (fun cs₆ _ b h ↦ ?_) _ _ _
          (follows_prodSumcheck cs₅ κ 1 w' p' (by simp [hw']) (by simp [hp']))
        obtain ⟨-, -, hbl, -, hb⟩ := h
        refine Follows.ret_require ?_ trivial
        change runW B lf { sv with claim := dot w'.toList p'.toList, alphas := sv.alphas ++ αs }
          b.1 * _ = _
        rw [hW' b.1 hbl, hb, dot_foldAllA b.1 w' p' (by rw [hw', hbl]) (by rw [hp', hbl])]
      · simp only [lanesOfV] at hrow0
        rw [← List.map_prod_left_eq_zip, List.all_eq_true]
        intro x hx
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        refine decide_eq_true ?_
        rw [hrow0 q (hq q hq'), novelEval_subspaceAt (by omega) _ (by
            rw [hplen, pow_succ]; omega), laneVal_zero]
        simp only [hplen, Enc.array_getD_toList, hp']
    | cons next rest' =>
      dsimp only
      simp only [levelHeight]
      have hok' : ladderOK κ (next :: rest') = true := by
        rw [ladderOK] at hok
        simp only [Bool.and_eq_true] at hok
        exact hok.2
      obtain ⟨hn1, -⟩ := ladderOK_cons hok'
      have hwf := levelWordFast_eq (κ := κ - next.fold) (by omega) next.fold next.logInvRate p'
      refine Follows.bind (fun cs₂ _ _ h ↦ ?_) _ _ _
        (Follows.commitS_commitP (rowShaped_self.mpr (by rw [hwf]; exact wellShaped_levelWord _ _ _ _)) cs)
      subst h
      refine Follows.bind (fun cs₄ z z' h ↦ ?_) _ _ _ (Follows.sampleN_sampleN _ κ)
      obtain ⟨rfl, rfl, hz⟩ := h
      refine Follows.bind (fun cs₆ _ y h ↦ ?_) _ _ _ (Follows.sendE_readE (dotA p' (eqTable z)) _)
      obtain ⟨rfl, rfl⟩ := h
      refine Follows.bind (fun cs₇ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ _)
      subst h
      refine Follows.bind (fun cs₈ queries queries' h ↦ ?_) _ _ _ (follows_sampleQueries _ _ _)
      obtain ⟨rfl, rfl, hq⟩ := h
      refine Follows.bind (fun cs₁₀ lam lam' h ↦ ?_) _ _ _ (Follows.sampleE_sampleE _)
      obtain ⟨rfl, rfl⟩ := h
      have hans' : answerOf (cs ++ [(κ - next.fold + next.logInvRate, 3 * 2 ^ next.fold,
          levelWordFast (κ - next.fold) next.fold next.logInvRate p')]) index queries =
            some (queries.map word) := by
        rw [answerOf, List.getElem?_append_left (by omega), hcsi, Option.map_some]
        exact congrArg some (List.map_congr_left fun q hq' ↦ by
          simp only; rw [Nat.mod_eq_of_lt (hq q hq')])
      refine Follows.bind (fun cs₁₁ _ words h ↦ ?_) _ _ _ (Follows.queryS_queryP hans'
        fun c hc ↦ by
          rw [List.getElem?_append_left (by omega), hcsi] at hc
          obtain rfl := Option.some.inj hc
          exact hq)
      obtain ⟨rfl, -, rfl⟩ := h
      refine follows_levelsA μ lf B (next :: rest') (index + 1) κ _ p' _ _
        (levelWordFast (κ - next.fold) next.fold next.logInvRate p') (3 * 2 ^ next.fold) hok'
        (by simp [hcs]) ?_
      intro level' hl'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
      subst hl'
      refine ⟨by rw [List.getElem?_append_right (by omega)]; simp [hcs]; rfl, ?_⟩
      refine levelInv_next hn1 (by omega) hp' hw' rfl (by simp only [List.length_append]; omega)
        hW' z hz lam queries _ ?_ _ ?_
      · exact batched_eq (lanesOfV index) word αs p' hp' (by omega) queries _
          fun q hq' ↦ hrow0 q (hq q hq')
      · intro q hq'
        simp only [lanesOfV, Nat.add_one_ne_zero, ite_false]
        rw [hwf, extRow_levelWord _ _ _ _ hq']

end MldsaGkr.Prover
