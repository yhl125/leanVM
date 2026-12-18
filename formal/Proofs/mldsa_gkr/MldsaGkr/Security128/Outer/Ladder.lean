/- Adapted from leanVM, Protocol/Whir/Params/{Deployed,Slack,Iface}.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Prices

namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Params (Cert listOf mkCode foldOf code_facts roundBoundsZero
  foldOf_eq_zero list_sum_range shape_word shape_commitStack isMultiaffine_of_multilinear)
open scoped ENNReal

set_option maxHeartbeats 2000000

theorem levelChecks_of_chain {κp : ℕ} {c : Cert} {rest : List Cert} {cfg : Whir.Level}
    {crest : List Whir.Level} (h : chainChecks κp (c :: rest) (cfg :: crest) = true) :
    levelChecks κp c cfg = true := by
  match rest, crest, h with
  | [], [], h => exact h
  | [], _ :: _, h => simp [chainChecks] at h
  | _ :: _, [], h => simp [chainChecks] at h
  | _ :: _, _ :: _, h =>
    simp only [chainChecks, Bool.and_eq_true] at h
    exact h.1.1.1.1

/-- **The ladder's groups** from the chain's checks. -/
theorem ladderOK_of_chain (codes : ℕ → LevelCode) :
    ∀ (cs : List Cert) (cfg : List Whir.Level) (κp i : ℕ), chainChecks κp cs cfg = true →
      (∀ j (hj : j < cs.length) (hj' : j < cfg.length),
        codes (i + j) = mkCode cs[j] cfg[j].fold) → LadderOK codes cap i cfg
  | [], _, _, _, h, _ => by simp [chainChecks] at h
  | [_], [], _, _, h, _ => by simp [chainChecks] at h
  | [_], _ :: _ :: _, _, _, h, _ => by simp [chainChecks] at h
  | _ :: _ :: _, [], _, _, h, _ => by simp [chainChecks] at h
  | _ :: _ :: _, [_], _, _, h, _ => by simp [chainChecks] at h
  | [c], [cfg], κp, i, h, hc => by
    have F := levelFacts_of (κprev := κp) (c := c) (cfg := cfg) h
    have h0 : codes i = mkCode c cfg.fold := hc 0 (by simp) (by simp)
    rw [LadderOK, h0]
    refine ⟨codesOf_fold', ?_, finalOK_of F⟩
    rw [(code_facts F.hR).2.1]
    exact F.hrate
  | c :: c' :: rest, cfg :: cfg' :: crest, κp, i, h, hc => by
    have h' := h
    simp only [chainChecks, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨h1, hl⟩, ho⟩, hκ1⟩, hrest⟩ := h'
    have F := levelFacts_of h1
    have F' := levelFacts_of (levelChecks_of_chain hrest)
    have h0 : codes i = mkCode c cfg.fold := hc 0 (by simp) (by simp)
    have h1' : codes (i + 1) = mkCode c' cfg'.fold := hc 1 (by simp) (by simp)
    rw [LadderOK, h0, h1']
    refine ⟨codesOf_fold', by rw [(code_facts F.hR).2.1]; exact F.hrate,
      midOK_of F F' hl ho hκ1, ?_⟩
    exact ladderOK_of_chain codes (c' :: rest) (cfg' :: crest) c.κ (i + 1) hrest fun j hj hj' ↦ by
      rw [show i + 1 + j = i + (j + 1) by omega]
      exact hc (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        (by simp only [List.length_cons] at hj' ⊢; omega)
where
  codesOf_fold' {c : Cert} {ℓ : ℕ} : ℓ = (mkCode c ℓ).ℓ := by
    unfold mkCode
    split_ifs <;> rfl

/-- Every level of a passing chain passes its own checks. -/
theorem chain_levelFacts : ∀ (cs : List Cert) (cfg : List Whir.Level) (κp : ℕ),
    chainChecks κp cs cfg = true → cs.length = cfg.length ∧
      ∀ j (hj : j < cs.length) (hj' : j < cfg.length), ∃ κprev, LevelFacts κprev cs[j] cfg[j]
  | [], _, _, h => by simp [chainChecks] at h
  | [_], [], _, h => by simp [chainChecks] at h
  | [_], _ :: _ :: _, _, h => by simp [chainChecks] at h
  | _ :: _ :: _, [], _, h => by simp [chainChecks] at h
  | _ :: _ :: _, [_], _, h => by simp [chainChecks] at h
  | [c], [cfg], κp, h => ⟨rfl, fun j hj _ ↦ by
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨κp, levelFacts_of h⟩⟩
  | c :: c' :: rest, cfg :: cfg' :: crest, κp, h => by
    have h' := h
    simp only [chainChecks, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, hrest⟩ := h'
    obtain ⟨hlen, ih⟩ := chain_levelFacts (c' :: rest) (cfg' :: crest) c.κ hrest
    refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, fun j hj hj' ↦ ?_⟩
    rcases j with _ | j
    · exact ⟨κp, levelFacts_of h1⟩
    · exact ih j (by simp only [List.length_cons] at hj ⊢; omega)
        (by simp only [List.length_cons] at hj' ⊢; omega)

/-! ### The shapes -/

/-- What `shapeOK` checks. -/
theorem shapeOK_facts {μ R : ℕ} (hok : shapeOK μ R = true) :
    ∃ cfg c rest, Whir.ladder μ R = some cfg ∧ certsOf μ R = c :: rest ∧
      chainChecks μ (c :: rest) cfg = true ∧ c.R = R ∧
      cfg.head?.map (·.fold) = some laneBits ∧ listOf c ≤ 2 ^ 12 ∧
      (maxStackedClaims + 1) * listOf c ≤ 2 ^ 64 := by
  unfold shapeOK at hok
  rcases hc : Whir.ladder μ R with _ | cfg <;> rcases hl : certsOf μ R with _ | ⟨c, rest⟩ <;>
    rw [hc, hl] at hok <;> simp only [Bool.false_eq_true] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  exact ⟨cfg, c, rest, rfl, rfl, h1, h2, h3, h4, h5⟩

theorem shapeOK_of_admissible {μ R : ℕ} (h : Whir.Admissible μ R) : shapeOK μ R = true :=
  shapeOK_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h

/-- A level of the ladder reads its certificate and its ladder level. -/
theorem codesOf_eq {μ R : ℕ} {cfg : List Whir.Level} (hc : Whir.ladder μ R = some cfg) (i : ℕ)
    (hi : i < (certsOf μ R).length) (hi' : i < cfg.length) :
    codesOf μ R i = mkCode (certsOf μ R)[i] cfg[i].fold := by
  simp [codesOf, certOf, foldOf, hc, List.getElem?_eq_getElem hi, List.getElem?_map,
    List.getElem?_eq_getElem hi']

/-- The chain of a passing shape, on its certificates. -/
theorem shape_chain {μ R : ℕ} (hok : shapeOK μ R = true) :
    ∃ cfg, Whir.ladder μ R = some cfg ∧ chainChecks μ (certsOf μ R) cfg = true := by
  obtain ⟨cfg, c, rest, hc, hl, hch, -⟩ := shapeOK_facts hok
  exact ⟨cfg, hc, by rw [hl]; exact hch⟩

/-- Each code's fold rounds. -/
noncomputable def deployedBounds {μ R : ℕ} (hok : shapeOK μ R = true) (j : ℕ) :
    RoundBounds (codesOf μ R j) cap :=
  if hj : j < (certsOf μ R).length ∧ j < ((Whir.ladder μ R).getD []).length then
    have F := facts hj
    (codesOf_at hj) ▸ roundBoundsMk F.choose_spec
  else roundBoundsZero _ (by
    rw [codesOf_fold]
    obtain ⟨cfg, hc, hch⟩ := shape_chain hok
    have hlen := (chain_levelFacts _ cfg μ hch).1
    simp only [hc, Option.getD_some, not_and_or, not_lt] at hj
    exact foldOf_eq_zero hc (by rcases hj with hj | hj <;> omega)) cap
where
  facts {j : ℕ} (hj : j < (certsOf μ R).length ∧ j < ((Whir.ladder μ R).getD []).length) :
      ∃ κprev, LevelFacts κprev (certsOf μ R)[j] ((Whir.ladder μ R).getD [])[j] := by
    obtain ⟨cfg, hc, hch⟩ := shape_chain hok
    have hj2 : j < cfg.length := by simpa [hc] using hj.2
    have := (chain_levelFacts _ cfg μ hch).2 j hj.1 hj2
    simpa [hc] using this
  codesOf_at {j : ℕ} (hj : j < (certsOf μ R).length ∧ j < ((Whir.ladder μ R).getD []).length) :
      mkCode (certsOf μ R)[j] ((Whir.ladder μ R).getD [])[j].fold = codesOf μ R j := by
    obtain ⟨cfg, -, -, hc, -⟩ := shapeOK_facts hok
    have hj2 := hj.2
    simp only [hc, Option.getD_some] at hj2 ⊢
    exact (codesOf_eq hc j hj.1 hj2).symm

/-- **Every level that folds has its threshold above its degree**, at every admissible shape: a
round's pre-image tuple is unique on its agreement set. -/
theorem codesOf_deg_lt {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) (h1 : 1 ≤ (codesOf μ R i).ℓ) :
    (codesOf μ R i).deg < (codesOf μ R i).A := by
  obtain ⟨cfg, hc, hch⟩ := shape_chain (shapeOK_of_admissible h)
  obtain ⟨hlen, hF⟩ := chain_levelFacts _ cfg μ hch
  rw [codesOf_fold] at h1
  have hi' : i < cfg.length := by
    by_contra hi
    rw [foldOf_eq_zero hc (by omega)] at h1
    omega
  have hi : i < (certsOf μ R).length := by omega
  obtain ⟨_, F⟩ := hF i hi hi'
  rw [codesOf_eq hc i hi hi', (code_facts F.hR).2.2.2.2.1, (code_facts F.hR).2.2.1]
  exact Cert.D_lt_thrHi F.ok

/-- Level 0 of an admissible shape. -/
structure Level0Facts (μ R : ℕ) (level : Whir.Level) (rest : List Whir.Level) : Prop where
  hc : Whir.ladder μ R = some (level :: rest)
  hℓ : level.fold = laneBits
  hμ : laneBits ≤ μ
  hκ₀ : (codesOf μ R 0).κ = μ - laneBits
  hR₀ : (codesOf μ R 0).R = R
  hthr : (codesOf μ R 0).deg < (codesOf μ R 0).A
  h64 : μ - laneBits + R ≤ 64
  hgap : 2 ^ (μ - laneBits + R) * (2 ^ (μ - laneBits) - 1) < thr0Of μ R * thr0Of μ R
  hL : listMax₀ μ R = jl (2 ^ (μ - laneBits + R)) (thr0Of μ R) (2 ^ (μ - laneBits) - 1)
  hL12 : listMax₀ μ R ≤ 2 ^ 12
  hlam : (maxStackedClaims + 1) * listMax₀ μ R ≤ 2 ^ 64
  hA : LadderOK (codesOf μ R) cap 0 (level :: rest)

theorem level0Facts {μ R : ℕ} (hok : shapeOK μ R = true) :
    ∃ level rest, Level0Facts μ R level rest := by
  obtain ⟨cfg, c, rest, hc, hl, hch, hR, hf, hL, hlam⟩ := shapeOK_facts hok
  obtain ⟨level, crest, rfl⟩ : ∃ level crest, cfg = level :: crest := by
    rcases cfg with _ | ⟨level, crest⟩
    · rcases rest <;> simp [chainChecks] at hch
    · exact ⟨level, crest, rfl⟩
  have F := levelFacts_of (levelChecks_of_chain hch)
  have hℓ : level.fold = laneBits := by simpa using hf
  have h0 : codesOf μ R 0 = mkCode c level.fold := by
    rw [codesOf_eq hc 0 (by simp [hl]) (by simp)]
    simp [hl]
  have hκ : c.κ = μ - laneBits := by have := F.hκ; omega
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := code_facts (ℓ := level.fold) F.hR
  have hthr0 : thr0Of μ R = c.thrHi := by rw [thr0Of, h0, e3]
  have hL0 : listMax₀ μ R = listOf c := by rw [listMax₀, h0, e6]
  refine ⟨level, crest, ⟨hc, hℓ, by have := F.hκ; omega, by rw [h0, e1, hκ], by rw [h0, e2, hR],
    by rw [h0, e5, e3]; exact Cert.D_lt_thrHi F.ok, by have := F.h64; omega, ?_, ?_,
    hL0 ▸ hL, hL0 ▸ hlam, ladderOK_of_chain _ (c :: rest) _ μ 0 hch fun j hj hj' ↦ by
      rw [Nat.zero_add, codesOf_eq hc j (by rw [hl]; exact hj) hj']
      simp [hl]⟩⟩
  · rw [hthr0, ← hκ, ← hR]
    exact F.hgap
  · rw [hL0, hthr0, ← hκ, ← hR]
    rfl

/-! ### Level 0's list -/

/-- The stacked opening's batching row with the ring's map: `(maxStackedClaims + 1)·L₀ ≤ 2^64`. -/
theorem lambda_row {μ R : ℕ} (h : Whir.Admissible μ R) :
    (maxStackedClaims + 1) * listMax₀ μ R ≤ 2 ^ 64 := by
  obtain ⟨_, _, F⟩ := level0Facts (shapeOK_of_admissible h)
  exact F.hlam

/-- Level 0's list is at most `2^12`. -/
theorem listMax₀_le {μ R : ℕ} (h : Whir.Admissible μ R) : listMax₀ μ R ≤ 2 ^ 12 := by
  obtain ⟨_, _, F⟩ := level0Facts (shapeOK_of_admissible h)
  exact F.hL12

/-- **The candidates at level 0's threshold** are finite, at most `listMax₀`. -/
theorem candidates_facts {μ R : ℕ} (h : Whir.Admissible μ R) (W : Word) :
    (Candidates μ R (thr0Of μ R) W).Finite ∧
      (Candidates μ R (thr0Of μ R) W).ncard ≤ listMax₀ μ R := by
  obtain ⟨_, _, F⟩ := level0Facts (shapeOK_of_admissible h)
  have hc := candidates_ncard_le (A := thr0Of μ R) F.hμ F.h64 [(0, 0, W)]
  refine ⟨hc.1, hc.2.trans ?_⟩
  rw [F.hL]
  exact card_tlist_le_jl _ _ _ _ F.hgap

/-- **A good trace ends on a good candidate** at the deployed parameters. -/
theorem traceGood_cands {μ R : ℕ} (h : Whir.Admissible μ R) (Bad : Column μ → Prop)
    (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ q ∈ Candidates μ R (thr0Of μ R) (wordOf cs 0), ¬ Bad q := by
  obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible h)
  exact exists_good_candidate (codesOf μ R) F.hμ F.hκ₀ F.hR₀ (by rw [← F.hA.head.1, F.hℓ])
    F.hthr Bad tr cs hg

/-! ### The stacked opening -/

noncomputable def deployedStackedSpec {μ R : ℕ} (h : Whir.Admissible μ R)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1) (Bad : Column μ → Prop) :
    Spec (verifyStackedOpeningG μ R claims)
      (fun h ↦ StackedPre μ R (thr0Of μ R) claims Bad (commits h))
      (fun tr h ↦ traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr (commits h)) cap
      (eBatch claims.length (listMax₀ μ R)) 0 :=
  match hc : Whir.ladder μ R with
  | some (level :: rest) =>
    have F : Level0Facts μ R level rest := by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
      have heq := F.hc
      rw [hc, Option.some.injEq, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact F
    stackedSpec claims hcl F.hc F.hℓ F.hμ F.hκ₀ F.hR₀ F.hthr
      (deployedBounds (shapeOK_of_admissible h)) F.hA (listMax₀ μ R)
      (fun W ↦ (candidates_facts h W).1) (fun W ↦ (candidates_facts h W).2) Bad
  | some [] => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
      have h' := F.hc
      rw [hc] at h'
      simp at h')
  | none => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
      have h' := F.hc
      rw [hc] at h'
      simp at h')
/-- The list bounds of every fold round: level `i`'s `ℓ_i` rounds, `jl n_i A_i d_i` each. -/
def roundListSum (μ R : ℕ) : ℕ :=
  ((List.range (certsOf μ R).length).map fun i ↦
    (codesOf μ R i).ℓ * (codesOf μ R i).listMax).sum

/-- **The counts of every admissible shape.** -/
theorem shape_counts : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    roundListSum μ R ≤ 510258 := by
  decide +kernel

theorem roundListSum_le {μ R : ℕ} (h : Whir.Admissible μ R) : roundListSum μ R ≤ 2 ^ 19 :=
  (shape_counts μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h).trans (by decide)

theorem roundListSum_eq (μ R : ℕ) :
    roundListSum μ R = ∑ i ∈ Finset.range (certsOf μ R).length,
      ∑ _j ∈ Finset.range (codesOf μ R i).ℓ, (codesOf μ R i).listMax := by
  simp only [roundListSum, list_sum_range, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## A round's list -/

/-- **A fold round's list**: at every round of level `i`, at most the level's list bound. -/
theorem card_tlist_round_le {μ R : ℕ} (h : Whir.Admissible μ R) {i : ℕ}
    (h1 : 1 ≤ (codesOf μ R i).ℓ) {ρ : Type} [Fintype ρ] (Q : ρ → Fin (codesOf μ R i).n → E) :
    (tlist (codesOf μ R i).dom Q (codesOf μ R i).A (codesOf μ R i).deg).card ≤
      (codesOf μ R i).listMax :=
  card_tlist_le_jl _ _ _ _ ((deployedBounds (shapeOK_of_admissible h) i).gap h1)

/-- The upstream interface requires the original cap. Assembly uses deployedStackedSpec directly. -/
noncomputable def openingIface : EndToEnd.Sound.OpeningIface where
  thr₀ := thr0Of
  listMax₀ := listMax₀
  ShapeOK₀ := ShapeOK₀
  word₀ cs := wordOf cs 0
  shape_word h := shape_word h
  shape_commitStack h := shape_commitStack h
  candidates_finite W h := (candidates_facts h W).1
  card_candidates_le W h := (candidates_facts h W).2
  listMax₀_le h := listMax₀_le h
  lambda_row h := lambda_row h
  multiaffine_eqEval := isMultiaffine_eqEval
  multiaffine_of_multilinear hw := isMultiaffine_of_multilinear hw
  TraceGood μ R Bad tr cs := traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs
  traceGood_cands h Bad tr cs hg := by
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil (traceGood_ne_nil _ cs tr 0 _ hg)
    exact ⟨wordOf (c :: rest) 0, rfl, traceGood_cands h Bad tr _ hg⟩
  stackedSpec h claims _ hcl Bad :=
    (deployedStackedSpec h claims hcl Bad).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      cap_msg le_rfl le_rfl

end MldsaGkr.Security128.Outer
