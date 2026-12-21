import MldsaGkr.Extraction.Scheduled.Rounds
import MldsaGkr.WhirExt.Sets.Counts
import MldsaGkr.Extraction.SetsBase.Scheduled.Extractor
import MldsaGkr.Extraction.SetsBase.Scheduled.Seed

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Profiles (suffixSchedule schedule)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom Finset
open scoped ENNReal

variable (p : Params) (hp : Wide p)

abbrev NBDataI := Extraction.Scheduled.NBDataI

def nbDataI (j : ℕ) (dg : Digest) (π : Proof) (ℓ₀ : Log) : Option NBDataI :=
  (extractorReplayI p hp j dg π (lookH ℓ₀) (lookF ℓ₀)).bind fun u ↦
  (WhirExt.decWhirCutS (suffixSchedule (variant p hp) j) (u.body.drop (mOff p hp j))).map fun t ↦ ⟨startOnI p hp dg π, u, t⟩

def starts (j : ℕ) : List ℕ := roundStarts (16+(j+1)) 0 0 (config (suffixSchedule (variant p hp) j))

namespace NBDataI

variable (j : ℕ) (d : NBDataI) (D : ExactDecoder) (cs : List (ℕ × ℕ × Word))

def kn : ℕ := innerKnown p hp j d.u.known

def rounds (h : List Ev) (g : ℕ) : List E :=
  ((starts p hp j).take g).map fun q ↦ (decRound (h.drop (mOff p hp j + q))).getD 0

open Classical in
noncomputable def badA (g : ℕ) (h : List Ev) : Finset E :=
  Finset.univ.filter fun α ↦ RoundBad D (Soundness.SetsRom.codes p hp j) cs d.t 0 g (NBDataI.rounds p hp j h g) α

noncomputable def target (ℓ : Log) (g : ℕ) : Option GrindTarget :=
  if d.kn p hp j ≤ g then (starts p hp j)[g]?.bind fun q ↦ (d.start ℓ).bind fun s0 ↦
    skTarget (lookF ℓ) (skInner p hp j) [] s0 (mOff p hp j + q + 2) (d.badA p hp j D cs g) else none

def cap (g : ℕ) : ℕ := roundCap (fun i _ ↦ (Soundness.SetsRom.codes p hp j i).listMax) d.t 0 g

noncomputable def weight (g : ℕ) : ℝ≥0∞ :=
  if d.kn p hp j ≤ g then (d.cap p hp j g : ℝ≥0∞) * 2⁻¹ ^ 192 else 0

end NBDataI

noncomputable def wordsOfI (ℓ₀ : Log) (u : UpToI) : List (ℕ × ℕ × Word) :=
  rootWordsI (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u.roots

theorem sk_opsI {j : ℕ} {g q : ℕ}
    (hq : (roundStarts (16+(j+1)) 0 0 (config (suffixSchedule (variant p hp) j)))[g]? = some q) :
    (skInner p hp j)[mOff p hp j + q + 1]? = some .read ∧
    (skInner p hp j)[mOff p hp j + q + 2]? = some .sample := by
  have hsk : skInner p hp j = (skFront p hp j ++ [Sound.Op.sample]) ++ skLevels (16+(j+1)) 0 0 (config (suffixSchedule (variant p hp) j)) := by
    delta skInner WhirExt.skWhirS
    rw [List.append_assoc]
  have key : ∀ c < 3, (skInner p hp j)[mOff p hp j + q + c]? = skFoldRound[c]? := by
    intro c hlt
    rw [hsk, show mOff p hp j + q + c = (skFront p hp j ++ [Sound.Op.sample]).length + (q+c) by simp [mOff]; lia,
      getElem?_append_add]
    exact skLevels_ops _ 0 0 (config (suffixSchedule (variant p hp) j)) g q hq c hlt
  exact ⟨(key 1 (by decide)).trans rfl, (key 2 (by decide)).trans rfl⟩

theorem nbDataI_shape {j : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (hd : nbDataI p hp j dg π ℓ₀ = some d) :
    DepthOK (variant p hp) j →
    (config (suffixSchedule (variant p hp) j)).length = (witnessCodes (suffixSchedule (variant p hp) j)).length ∧
      TraceShape (Soundness.SetsRom.codes p hp j) (config (suffixSchedule (variant p hp) j)).length d.t 0 ∧
      (traceRounds d.t).length = (starts p hp j).length := by
  intro hs
  unfold nbDataI at hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact WhirExt.nbData_shape (Soundness.SetsRom.suffix_checked p hp hs) ht

theorem sum_weightI_le {j : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (ok : DepthOK (variant p hp) j)
    (hd : nbDataI p hp j dg π ℓ₀ = some d) :
    ∑ g ∈ range (starts p hp j).length, d.weight p hp j g ≤ WhirExt.liftErrorS (schedule (variant p hp) j) := by
  obtain ⟨hlen, hsh, hR⟩ := nbDataI_shape p hp hd ok
  delta WhirExt.liftErrorS
  calc ∑ g ∈ range (starts p hp j).length, d.weight p hp j g
      ≤ ∑ g ∈ range (starts p hp j).length, (d.cap p hp j g : ℝ≥0∞) * 2⁻¹ ^ 192 := sum_le_sum fun g _ ↦ by
        unfold NBDataI.weight
        split_ifs
        · exact le_rfl
        · exact zero_le
    _ = ((∑ g ∈ range (starts p hp j).length, d.cap p hp j g : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
        rw [Nat.cast_sum, sum_mul]
    _ ≤ _ := by
        gcongr
        rw [← hR]
        unfold NBDataI.cap
        rw [sum_roundCap _ d.t 0 hsh, Nat.sub_zero, hlen]
        delta Soundness.SetsRom.codes
        simp only [Nat.zero_add]
        delta WhirExt.roundListSumS
        simp [list_sum_range]
        exact le_rfl

theorem card_badI_le {j : ℕ} {dg : Digest} {π : Proof} {ℓ₀ : Log} {d : NBDataI}
    (ok : DepthOK (variant p hp) j)
    (hd : nbDataI p hp j dg π ℓ₀ = some d) (D : ExactDecoder) (cs : List (ℕ × ℕ × Word)) (g : ℕ) (h : List Ev) :
    (d.badA p hp j D cs g h).card ≤ d.cap p hp j g := by
  obtain ⟨-, hsh, -⟩ := nbDataI_shape p hp hd ok
  exact card_roundBadA_le (capL := fun i _ ↦ (Soundness.SetsRom.codes p hp j i).listMax)
    (fun i _ m Q _ hj ↦ WhirExt.card_tlist_round_leS (Soundness.SetsRom.suffix_checked p hp ok) (by omega) Q) d.t 0 g _ hsh

end MldsaGkr.Extraction.SetsBase.Scheduled
