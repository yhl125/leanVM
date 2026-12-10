import MldsaGkr.Extraction.Scheduled.Extractor
import LeanVM.Protocol.EndToEnd.Sound.NoBadProb

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom Finset
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

structure NBDataI where
  s0 : VerifierProgramState
  u : UpToI
  t : WhirTrace

def nbDataI (p : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) : Option NBDataI :=
  ((Proof.Rom.innerSeed dg).run (lookH ℓ₀) (lookF ℓ₀)).bind fun seed ↦
  (replayUpToI (lookF ℓ₀) p (startState π seed)).bind fun u ↦
  (WhirExt.decWhirCutS (generated p) (u.body.drop (mOff p))).map fun t ↦ ⟨startState π seed, u, t⟩

def starts (p : ℕ) : List ℕ := roundStarts (16 + p) 0 0 (config (generated p))

namespace NBDataI

variable (p : ℕ) (d : NBDataI) (D : NearDecoder) (cs : List (ℕ × ℕ × Word))

def kn : ℕ := innerKnown p d.u.known

def rounds (h : List Ev) (g : ℕ) : List FoldRound :=
  ((starts p).take g).map fun q ↦ (decRound (h.drop (mOff p + q))).getD ⟨0, 0⟩

open Classical in
noncomputable def badA (g : ℕ) (h : List Ev) : Finset E :=
  Finset.univ.filter fun α ↦ ∃ β, RoundBad D (codes (generated p)) cs d.t 0 g (NBDataI.rounds p h g) α β

open Classical in
noncomputable def badB (g q : ℕ) (h : List Ev) : Finset E :=
  Finset.univ.filter fun β ↦
    RoundBad D (codes (generated p)) cs d.t 0 g (NBDataI.rounds p h g) (alphaAt h (mOff p + q + 5)) β

noncomputable def target (ℓ : Log) : ℕ × Bool → Option GrindTarget
  | (g, false) => if d.kn p ≤ g then (starts p)[g]?.bind fun q ↦
      skTarget (lookF ℓ) (skInner p) [] d.s0 (mOff p + q + 4) (d.badA p D cs g) else none
  | (g, true) => if g = d.kn p then (starts p)[g]?.bind fun q ↦
      skTarget (lookF ℓ) (skInner p) [] d.s0 (mOff p + q + 6) (d.badB p D cs g q) else none

def cap (g : ℕ) : ℕ := roundCap (fun i j ↦ roundList (codes (generated p) i) j) d.t 0 g

noncomputable def weight : ℕ × Bool → ℝ≥0∞
  | (g, false) => if d.kn p ≤ g then 2⁻¹ ^ 7 * (d.cap p g : ℝ≥0∞) * 2⁻¹ ^ 128 else 0
  | (g, true) => if g = d.kn p then (d.cap p g : ℝ≥0∞) * 2⁻¹ ^ 128 else 0

end NBDataI

noncomputable def wordsOfI (ℓ₀ : Log) (u : UpToI) : List (ℕ × ℕ × Word) :=
  rootWordsI (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u.roots

theorem sk_opsI {p : ℕ} {g q : ℕ}
    (hq : (roundStarts (16 + p) 0 0 (config (generated p)))[g]? = some q) :
    (skInner p)[mOff p + q + 4]? = some (.grind Whir.foldGrindingBits) ∧
      (skInner p)[mOff p + q + 5]? = some .sample ∧ (skInner p)[mOff p + q + 6]? = some .sample := by
  have hsk : skInner p = (skFront p ++ [Sound.Op.sample]) ++ skLevels (16+p) 0 0 (config (generated p)) := by
    simp [skInner, WhirExt.skWhirS, List.append_assoc]
  have key : ∀ c < 7, (skInner p)[mOff p + q + c]? = skFoldRound[c]? := by
    intro c hlt
    rw [hsk, show mOff p + q + c = (skFront p ++ [Sound.Op.sample]).length + (q+c) by simp [mOff]; lia,
      getElem?_append_add]
    exact skLevels_ops _ 0 0 (config (generated p)) g q hq c hlt
  exact ⟨(key 4 (by decide)).trans rfl, (key 5 (by decide)).trans rfl, (key 6 (by decide)).trans rfl⟩

theorem nbDataI_shape {p : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (hd : nbDataI p dg π ℓ₀ = some d) :
    Checked p (generated p) →
    (config (generated p)).length = (witnessCodes (generated p)).length ∧
      TraceShape (codes (generated p)) (config (generated p)).length d.t 0 ∧
      (traceRounds d.t).length = (starts p).length := by
  intro hs
  unfold nbDataI at hd
  obtain ⟨seed, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact WhirExt.nbData_shape hs ht

theorem sum_weightI_le {p : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (lo : 4 ≤ p) (hi : p ≤ 24) (hs : Checked p (generated p))
    (hd : nbDataI p dg π ℓ₀ = some d) :
    ∑ i ∈ Finset.range (starts p).length ×ˢ (Finset.univ : Finset Bool), d.weight p i ≤ WhirExt.liftErrorS (generated p) := by
  obtain ⟨hlen, hsh, hR⟩ := nbDataI_shape hd hs
  rw [sum_product]
  simp only [Fintype.sum_bool, NBDataI.weight]
  rw [sum_add_distrib, WhirExt.liftErrorS]
  refine (add_comm _ _).le.trans (add_le_add ?_ ?_)
  · -- The proofs of work: every round's list, `2^-135` a tuple.
    calc ∑ g ∈ range (starts p).length, (if d.kn p ≤ g then 2⁻¹ ^ 7 * (d.cap p g : ℝ≥0∞) * 2⁻¹ ^ 128
          else 0)
        ≤ ∑ g ∈ range (starts p).length, (d.cap p g : ℝ≥0∞) * 2⁻¹ ^ 135 := by
          refine sum_le_sum fun g _ ↦ ?_
          split_ifs
          · rw [show (2 : ℝ≥0∞)⁻¹ ^ 135 = 2⁻¹ ^ 7 * 2⁻¹ ^ 128 by rw [← pow_add]]
            ring_nf
            rfl
          · exact zero_le
      _ = ((∑ g ∈ range (starts p).length, d.cap p g : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 135 := by
          rw [Nat.cast_sum, sum_mul]
      _ ≤ (WhirExt.roundListSumS (generated p) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 135 := by
          gcongr
          rw [← hR]
          unfold NBDataI.cap
          rw [sum_roundCap _ d.t 0 hsh, Nat.sub_zero, hlen]
          simp only [Nat.zero_add]
          simp [WhirExt.roundListSumS, list_sum_range]
  · -- The `β`: one round's list, `2^-128` a tuple.
    rw [sum_ite_eq']
    split_ifs with hk
    · gcongr
      refine roundCap_le (L := (config (generated p)).length) (fun i j hi hj ↦ ?_) d.t 0 _ hsh
        (by rw [hR]; exact mem_range.mp hk)
      have slim := (WhirExt.slack_counts lo ‹p ≤ 24›).2
      simp only [WhirExt.roundListsLeS, List.all_eq_true, List.mem_range, decide_eq_true_eq] at slim
      exact slim i (by lia) j hj
    · exact zero_le

theorem card_badI_le {p : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (lo : 4 ≤ p) (hi : p ≤ 24) (hs : Checked p (generated p))
    (hd : nbDataI p dg π ℓ₀ = some d) (D : NearDecoder) (cs : List (ℕ × ℕ × Word)) (g q : ℕ) (h : List Ev) :
    (d.badA p D cs g h).card ≤ d.cap p g ∧ (d.badB p D cs g q h).card ≤ d.cap p g := by
  obtain ⟨hlen, hsh, -⟩ := nbDataI_shape hd hs
  have hcap : ∀ i j m (Q : (Fin (m + 1) → Bool) → Fin ((codes (generated p)) i).n → E), i < (config (generated p)).length →
      j < ((codes (generated p)) i).ℓ →
      (tlist ((codes (generated p)) i).dom Q (((codes (generated p)) i).thr (j + 1) - 1) ((codes (generated p)) i).deg).card ≤
        roundList ((codes (generated p)) i) j := fun i j m Q hi hj ↦
    by
      refine (card_le_card fun U hU ↦ ?_).trans
        (WhirExt.card_tlist_round_leS (WhirExt.slack_counts lo ‹p ≤ 24›).1 (hlen ▸ hi) j Q)
      obtain ⟨h1, h2⟩ := (mem_tlist _ _ _ _ _).mp hU
      refine (mem_tlist _ _ _ _ _).mpr ⟨h1, le_trans ?_ h2⟩
      simp only [LevelCode.thr]
      lia
  exact ⟨card_roundBadA_le hcap d.t 0 g _ hsh, card_roundBadB_le hcap _ d.t 0 g _ hsh⟩

end MldsaGkr.Extraction.Scheduled
