import MldsaGkr.Proof.Keccak.Table
import MldsaGkr.Verifier.Subject
import MldsaGkr.Verifier.Stability
import LeanVM.Protocol.EndToEnd.Front.PubEscape

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge
open StatementTree (Count Shape)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open VerifierProgram Finset
open scoped ENNReal
noncomputable section
open scoped Classical

variable (n : StatementTree.Shape)
abbrev Candidate := Column (16+n.depth)

def stack (q : Candidate n) : Records.Stack n.size := fun i =>
  (q.values.get ⟨i.val, by
    have hs : 2^(16+n.depth) = n.size*65536 := by rw [pow_add,n.pow_depth,Nat.mul_comm]; rfl
    exact i.isLt.trans_eq hs.symm⟩).toBitVec

theorem stackOf_eq (n : StatementTree.Shape) (q : Candidate n) : Verifier.stackOf n n.depth q = some (stack n q) := by
  simp [Verifier.stackOf]; rfl

variable (n : Verifier.Subject)

def frozen (h₀ : List Ev) (_ : List Ev) : Set (Candidate n) :=
  {q | n.winner h₀ = some q}

theorem frozen_stable (h₀) : Stable (frozen n h₀) := fun _ _ _ => rfl

theorem frozen_card (h₀ h) : (frozen n h₀ h).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro a ha b hb
  exact Option.some.inj (Eq.trans (Eq.symm ha) hb)

def alive (R : Candidate n → Prop) (acc : List E) (q : Candidate n) :=
  ZeroOn (delta n (stack n q)) acc (n.depth+13) ∧ R q

theorem instance_escape (R : Candidate n → Prop) (acc : List E) (q : Candidate n)
    (hl : acc.length < height n) (hq : ¬ alive n R acc q) :
    avgE (fun c => indE (alive n R (acc++[c]) q)) ≤ errE 1 := by
  by_cases hR : R q
  · refine (avgE_mono fun c => indE_mono fun hc => hc.1).trans ?_
    exact zeroOn_escape _ (by change acc.length < n.depth+7 at hl; lia) (fun hz => hq ⟨hz,hR⟩)
  · exact (avgE_mono fun c => indE_mono (q := False) fun h => hR h.2).trans
      ((avgE_le_of_le fun _ => (indE_of_not not_false).le).trans zero_le)

def instanceSpec (h₀ : List Ev) (R : Candidate n → Prop) (εmax : ℝ≥0∞) :
    Spec (sampleChallenges (height n)) (Doomed (frozen n h₀) (alive n R []))
      (fun inst h => inst.length = height n ∧ Doomed (frozen n h₀) (alive n R inst) h)
      εmax (errE (height n)) 0 := by
  have esc (acc : List E) (q : Candidate n) (hq : ¬ alive n R acc q) :
      avgE (fun c => indE (alive n R (acc++[c]) q)) ≤ ztE (height n) acc.length := by
    unfold ztE
    split_ifs with hl
    · exact instance_escape n R acc q hl hq
    · exact avgE_indE_le_one _
  apply (doomSampleN (T := 0) (frozen_stable n h₀) (frozen_card n h₀) (alive n R)
    (ztE (height n)) esc (height n) []).mono (fun _ h => h) (fun _ _ h => by simpa using h) le_rfl
  · apply le_of_eq
    simp [ztE, errE, Finset.sum_ite_of_true]
  · exact le_rfl

theorem lane_escape (δ μ : ℕ → E) (R : Prop) (acc : List E)
    (hq : ¬ (ZeroOn δ acc 5 ∧ ZeroOn μ acc 5 ∧ R)) :
    avgE (fun c => indE (ZeroOn δ (acc++[c]) 5 ∧ ZeroOn μ (acc++[c]) 5 ∧ R)) ≤
      ztE 5 acc.length := by
  unfold ztE
  split_ifs with hn
  · by_cases hR : R
    · by_cases hz : ZeroOn δ acc 5
      · exact (avgE_mono fun c => indE_mono fun hc => hc.2.1).trans
          (zeroOn_escape μ hn fun hb => hq ⟨hz,hb,hR⟩)
      · exact (avgE_mono fun c => indE_mono fun hc => hc.1).trans (zeroOn_escape δ hn hz)
    · exact (avgE_mono fun c => indE_mono (q := False) fun h => hR h.2.2).trans
        ((avgE_le_of_le fun _ => (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _

def laneSpec (h₀ : List Ev) (R : Candidate n → Prop) {inst out : List E}
    (hi : inst.length = height n) (ho : out.length = 25) :
    Spec (sampleChallenges 5) (Doomed (frozen n h₀) (alive n R inst))
      (fun a => Doomed (frozen n h₀) fun q =>
        OutTrue (height n) (qk n (stack n q)) inst (Verifier.laneClaim a out) ∧
        MidTrue (height n) (qk n (stack n q)) inst (Verifier.laneClaim a out).1 ∧
        InTrue (height n) (qk n (stack n q)) inst ([],0) ∧
        wireTrue n (stack n q) inst out ∧ R q)
      εmsg (errE 6) ((↑(1 : ℕ) : ℝ≥0∞) * errE 1) := by
  let tests := fun a q => ZeroOn (outDelta n (stack n q) inst out) a 5 ∧
    ZeroOn (midDelta n (stack n q) inst) a 5 ∧ wireTrue n (stack n q) inst out ∧ R q
  refine (doomSampleN (εmax := εmsg) (T := (↑(1 : ℕ) : ℝ≥0∞) * errE 1)
    (frozen_stable n h₀) (frozen_card n h₀) tests (ztE 5)
    (fun a q => lane_escape _ _ _ a) 5 []).mono ?_ ?_ le_rfl ?_ le_rfl
  · exact fun _ hd => Doomed.mono hd fun q ⟨o,m,w,r⟩ =>
      ⟨lane_zero_entry n (stack n q) hi o m w,r⟩
  · intro a _ hd
    refine Doomed.mono hd.2 fun q ⟨o,m,_,w,r⟩ => ?_
    obtain ⟨x,y⟩ := (lane_zero_full n (stack n q) ho hd.1).mpr ⟨o,m⟩
    exact ⟨x,y,w,r⟩
  · rw [List.length_nil,batchLead_eq,Nat.cast_one,one_mul,one_mul,errE_add]

def post (h₀ : List Ev) (R : Candidate n → Prop) (k : Verifier.KeccakResult) :=
  Doomed (frozen n h₀) fun q => slicesTrue (height n) (qk n (stack n q)) k.point k.slices ∧ wireTrue n (stack n q) k.inst k.out ∧ R q

theorem lane_length (a out : List E) : (Verifier.laneClaim a out).1.length = 1600 := by
  simp only [Verifier.laneClaim,keccakOutputWeights_length]

set_option maxRecDepth 8192 in
def keccakSpec (h₀ : List Ev) (R : Candidate n → Prop) (T : ℝ≥0∞) (hT : T ≤ εmsg) :
    Spec (Verifier.keccakFrag n.depth) (Doomed (frozen n h₀) (alive n R []))
      (post n h₀ R) εmsg (errE (height n)) T := by
  let C := frozen n h₀
  have hs := frozen_stable n h₀
  have hc := frozen_card n h₀
  have small (d : Nat) (hd : d ≤ 92) : errE d ≤ εmsg := by
    simpa [errE,div_eq_mul_inv] using
      LeanVM.Protocol.EndToEnd.Sound.discount_le 0 d (hd.trans (by decide))
  unfold Verifier.keccakFrag
  simp only [grindingBits,grindProofOfWork,ite_true,VerifierProgram.ret_bind,VerifierProgram.bind_eq]
  refine (instanceSpec n h₀ R εmsg).bind' fun inst => ?_
  by_cases hi : inst.length = height n
  · refine ((doomReadN (T := errE 6) hs (alive n R inst) (small 6 (by decide)) 24).mono
      (fun _ h => h.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
    by_cases ho : out.length = 25
    · let carry := fun q => wireTrue n (stack n q) inst out ∧ R q
      refine ((laneSpec n h₀ R hi ho).mono (fun _ h => h.2)
        (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun a => ?_
      refine (gkrSpec (T := T) (output := Verifier.laneClaim a out) (inputs := ([],0))
        hs hc carry (fun q => qk n (stack n q)) (n.depth+3) hi (lane_length a out) hT
        (by simpa using small 92 (by decide))
        (by simpa using small 3 (by decide))
        (by simp only [Nat.cast_one,one_mul,errE_add]; exact small 4 (by decide))).bind' ?_
      rintro ⟨pt,slices⟩
      exact (Spec.ret _).mono (fun _ h => h.2.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ hd => ho hd.1) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hd => hi hd.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- SEP and GoodCand are frozen at the entry. Failure of any deterministic verifier
    check has no return. The two stability lemmas recover the live history predicates. -/
def keccakSpec_framed (h₀ : List Ev) (d : Verifier.Digest) (R : Candidate n → Prop)
    (T : ℝ≥0∞) (hT : T ≤ εmsg) :
    Spec (Verifier.keccakFrag n.depth)
      (fun h => n.separated h₀ ∧
        (n.good d h₀ ∨ Doomed (frozen n h₀) (alive n R []) h))
      (fun k h => n.separated h₀ ∧ (n.good d h₀ ∨ post n h₀ R k h))
      εmsg (errE (height n)) T := by
  let good := n.good d h₀
  let R' := fun q => ¬ good ∧ R q
  apply ((keccakSpec n h₀ R' T hT).frame (fun _ => n.separated h₀)
    (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
  · rintro h ⟨sep,hg|hd⟩
    · exact ⟨sep,fun _ _ ha => ha.2.1 hg⟩
    · exact ⟨sep,Doomed.mono hd fun _ ha => ⟨ha.1,ha.2.2⟩⟩
  · rintro k h ⟨sep,hd⟩
    refine ⟨sep,?_⟩
    by_cases hg : good
    · exact Or.inl hg
    · exact Or.inr (Doomed.mono hd fun q ⟨hs,hw,hR⟩ => ⟨hs,hw,hg,hR⟩)

end
end MldsaGkr.Proof.Keccak
