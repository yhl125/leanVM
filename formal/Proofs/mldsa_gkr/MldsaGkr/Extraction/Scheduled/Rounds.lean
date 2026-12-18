import MldsaGkr.Extraction.Scheduled.Extractor
import MldsaGkr.Extraction.Scheduled.Seed

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom Finset
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

structure NBDataI where
  start : Log → Option VerifierProgramState
  u : UpToI
  t : WhirTrace

def nbDataI (p : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) : Option NBDataI :=
  (extractorReplayI p dg π (lookH ℓ₀) (lookF ℓ₀)).bind fun u ↦
  (WhirExt.decWhirCutS (generated p) (u.body.drop (mOff p))).map fun t ↦ ⟨startOnI dg π, u, t⟩

def starts (p : ℕ) : List ℕ := roundStarts (16 + p) 0 0 (config (generated p))

namespace NBDataI

variable (p : ℕ) (d : NBDataI) (D : ExactDecoder) (cs : List (ℕ × ℕ × Word))

def kn : ℕ := innerKnown p d.u.known

def rounds (h : List Ev) (g : ℕ) : List E :=
  ((starts p).take g).map fun q ↦ (decRound (h.drop (mOff p + q))).getD 0

open Classical in
noncomputable def badA (g : ℕ) (h : List Ev) : Finset E :=
  Finset.univ.filter fun α ↦ RoundBad D (codes (generated p)) cs d.t 0 g (NBDataI.rounds p h g) α

noncomputable def target (ℓ : Log) (g : ℕ) : Option GrindTarget :=
  if d.kn p ≤ g then (starts p)[g]?.bind fun q ↦ (d.start ℓ).bind fun s0 ↦
    skTarget (lookF ℓ) (skInner p) [] s0 (mOff p + q + 2) (d.badA p D cs g) else none

def cap (g : ℕ) : ℕ := roundCap (fun i _ ↦ (codes (generated p) i).listMax) d.t 0 g

noncomputable def weight (g : ℕ) : ℝ≥0∞ :=
  if d.kn p ≤ g then (d.cap p g : ℝ≥0∞) * 2⁻¹ ^ 192 else 0

end NBDataI

noncomputable def wordsOfI (ℓ₀ : Log) (u : UpToI) : List (ℕ × ℕ × Word) :=
  rootWordsI (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u.roots

theorem sk_opsI {p : ℕ} {g q : ℕ}
    (hq : (roundStarts (16 + p) 0 0 (config (generated p)))[g]? = some q) :
    (skInner p)[mOff p + q + 1]? = some .read ∧
    (skInner p)[mOff p + q + 2]? = some .sample := by
  have hsk : skInner p = (skFront p ++ [Sound.Op.sample]) ++ skLevels (16+p) 0 0 (config (generated p)) := by
    simp [skInner, WhirExt.skWhirS, List.append_assoc]
  have key : ∀ c < 3, (skInner p)[mOff p + q + c]? = skFoldRound[c]? := by
    intro c hlt
    rw [hsk, show mOff p + q + c = (skFront p ++ [Sound.Op.sample]).length + (q+c) by simp [mOff]; lia,
      getElem?_append_add]
    exact skLevels_ops _ 0 0 (config (generated p)) g q hq c hlt
  exact ⟨(key 1 (by decide)).trans rfl, (key 2 (by decide)).trans rfl⟩

theorem nbDataI_shape {p : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (hd : nbDataI p dg π ℓ₀ = some d) :
    Checked p (generated p) →
    (config (generated p)).length = (witnessCodes (generated p)).length ∧
      TraceShape (codes (generated p)) (config (generated p)).length d.t 0 ∧
      (traceRounds d.t).length = (starts p).length := by
  intro hs
  unfold nbDataI at hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact WhirExt.nbData_shape hs ht

theorem sum_weightI_le {p : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (_lo : 4 ≤ p) (_hi : p ≤ 24) (hs : Checked p (generated p))
    (hd : nbDataI p dg π ℓ₀ = some d) :
    ∑ g ∈ range (starts p).length, d.weight p g ≤ WhirExt.liftErrorS (generated p) := by
  obtain ⟨hlen, hsh, hR⟩ := nbDataI_shape hd hs
  unfold WhirExt.liftErrorS
  calc ∑ g ∈ range (starts p).length, d.weight p g
      ≤ ∑ g ∈ range (starts p).length, (d.cap p g : ℝ≥0∞) * 2⁻¹ ^ 192 := sum_le_sum fun g _ ↦ by
        unfold NBDataI.weight
        split_ifs
        · exact le_rfl
        · exact zero_le
    _ = ((∑ g ∈ range (starts p).length, d.cap p g : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
        rw [Nat.cast_sum, sum_mul]
    _ ≤ _ := by
        gcongr
        rw [← hR]
        unfold NBDataI.cap
        rw [sum_roundCap _ d.t 0 hsh, Nat.sub_zero, hlen]
        simp only [Nat.zero_add]
        simp [WhirExt.roundListSumS, list_sum_range]

theorem card_badI_le {p : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (_lo : 4 ≤ p) (_hi : p ≤ 24) (hs : Checked p (generated p))
    (hd : nbDataI p dg π ℓ₀ = some d) (D : ExactDecoder) (cs : List (ℕ × ℕ × Word)) (g : ℕ) (h : List Ev) :
    (d.badA p D cs g h).card ≤ d.cap p g := by
  obtain ⟨-, hsh, -⟩ := nbDataI_shape hd hs
  exact card_roundBadA_le (capL := fun i _ ↦ (codes (generated p) i).listMax)
    (fun i j m Q _ hj ↦ WhirExt.card_tlist_round_leS hs (by omega) Q) d.t 0 g _ hsh

end MldsaGkr.Extraction.Scheduled
