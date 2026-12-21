import MldsaGkr.Proof.Keccak.Sets.Table
import MldsaGkr.Proof.Keccak.Spec
import MldsaGkr.Verifier.Sets.Premises

namespace MldsaGkr.Proof.Keccak.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open VerifierProgram Finset
open scoped ENNReal
noncomputable section
open scoped Classical

variable (p : Params) (hp : Wide p) (n : Verifier.Sets.Subject (variant p hp))

def alive (R : Verifier.Sets.Candidate n.toShape → Prop) (acc : List E) (q : Verifier.Sets.Candidate n.toShape) :=
  ZeroOn (delta p hp n.toShape (Verifier.Sets.stack n.toShape q)) acc ((Verifier.Sets.height (variant p hp) n.toShape)+6) ∧ R q

theorem instance_escape (R : Verifier.Sets.Candidate n.toShape → Prop) (acc : List E) (q : Verifier.Sets.Candidate n.toShape)
    (hl : acc.length < (Verifier.Sets.height (variant p hp) n.toShape)) (hq : ¬ alive p hp n R acc q) :
    avgE (fun c => indE (alive p hp n R (acc++[c]) q)) ≤ errE 1 := by
  by_cases hR : R q
  · refine (avgE_mono fun c => indE_mono fun hc => hc.1).trans ?_
    exact zeroOn_escape _ (by omega) (fun hz => hq ⟨hz,hR⟩)
  · exact (avgE_mono fun c => indE_mono (q := False) fun h => hR h.2).trans
      ((avgE_le_of_le fun _ => (indE_of_not not_false).le).trans zero_le)

def instanceSpec (h₀ : List Ev) (R : Verifier.Sets.Candidate n.toShape → Prop) (εmax : ℝ≥0∞) :
    Spec (sampleChallenges (Verifier.Sets.height (variant p hp) n.toShape))
      (Doomed (Verifier.Sets.frozen n h₀) (alive p hp n R []))
      (fun inst h => inst.length = (Verifier.Sets.height (variant p hp) n.toShape) ∧
        Doomed (Verifier.Sets.frozen n h₀) (alive p hp n R inst) h)
      εmax (errE (Verifier.Sets.height (variant p hp) n.toShape)) 0 := by
  have esc (acc : List E) (q : Verifier.Sets.Candidate n.toShape) (hq : ¬ alive p hp n R acc q) :
      avgE (fun c => indE (alive p hp n R (acc++[c]) q)) ≤ ztE (Verifier.Sets.height (variant p hp) n.toShape) acc.length := by
    unfold ztE
    split_ifs with hl
    · exact instance_escape p hp n R acc q hl hq
    · exact avgE_indE_le_one _
  apply (doomSampleN (T := 0) (Verifier.Sets.frozen_stable n h₀) (Verifier.Sets.frozen_card n h₀) (alive p hp n R)
    (ztE (Verifier.Sets.height (variant p hp) n.toShape)) esc (Verifier.Sets.height (variant p hp) n.toShape) []).mono (fun _ h => h) (fun _ _ h => by simpa using h) le_rfl
  · apply le_of_eq
    simp [ztE, errE, Finset.sum_ite_of_true]
  · exact le_rfl

def laneSpec (h₀ : List Ev) (R : Verifier.Sets.Candidate n.toShape → Prop) {inst out : List E}
    (hi : inst.length = (Verifier.Sets.height (variant p hp) n.toShape)) (ho : out.length = 25) :
    Spec (sampleChallenges 5) (Doomed (Verifier.Sets.frozen n h₀) (alive p hp n R inst))
      (fun a => Doomed (Verifier.Sets.frozen n h₀) fun q =>
        OutTrue (Verifier.Sets.height (variant p hp) n.toShape) (qk n.toShape (Verifier.Sets.stack n.toShape q)) inst (Verifier.laneClaim a out) ∧
        MidTrue (Verifier.Sets.height (variant p hp) n.toShape) (qk n.toShape (Verifier.Sets.stack n.toShape q)) inst (Verifier.laneClaim a out).1 ∧
        InTrue (Verifier.Sets.height (variant p hp) n.toShape) (qk n.toShape (Verifier.Sets.stack n.toShape q)) inst ([],0) ∧
        wireTrue p hp n.toShape (Verifier.Sets.stack n.toShape q) inst out ∧ R q)
      εmsg (errE 6) ((↑(1 : ℕ) : ℝ≥0∞) * errE 1) := by
  let tests := fun a q =>
    ZeroOn (outDelta p hp n.toShape (Verifier.Sets.stack n.toShape q) inst out) a 5 ∧
    ZeroOn (midDelta p hp n.toShape (Verifier.Sets.stack n.toShape q) inst) a 5 ∧ wireTrue p hp n.toShape (Verifier.Sets.stack n.toShape q) inst out ∧ R q
  refine (doomSampleN (εmax := εmsg) (T := (↑(1 : ℕ) : ℝ≥0∞) * errE 1)
    (Verifier.Sets.frozen_stable n h₀) (Verifier.Sets.frozen_card n h₀) tests (ztE 5)
    (fun a q => lane_escape _ _ _ a) 5 []).mono ?_ ?_ le_rfl ?_ le_rfl
  · exact fun _ hd => Doomed.mono hd fun q ⟨o,m,w,r⟩ =>
      ⟨lane_zero_entry p hp n.toShape (Verifier.Sets.stack n.toShape q) hi o m w,r⟩
  · intro a _ hd
    refine Doomed.mono hd.2 fun q ⟨o,m,_,w,r⟩ => ?_
    obtain ⟨x,y⟩ := (lane_zero_full p hp n.toShape (Verifier.Sets.stack n.toShape q) ho hd.1).mpr ⟨o,m⟩
    exact ⟨x,y,w,r⟩
  · rw [List.length_nil,batchLead_eq,Nat.cast_one,one_mul,one_mul,errE_add]

def post (h₀ : List Ev) (R : Verifier.Sets.Candidate n.toShape → Prop) (k : Verifier.KeccakResult) :=
  Doomed (Verifier.Sets.frozen n h₀) fun q =>
    slicesTrue (Verifier.Sets.height (variant p hp) n.toShape) (qk n.toShape (Verifier.Sets.stack n.toShape q)) k.point k.slices ∧
    wireTrue p hp n.toShape (Verifier.Sets.stack n.toShape q) k.inst k.out ∧ R q

set_option maxRecDepth 8192 in
def keccakSpec (h₀ : List Ev) (R : Verifier.Sets.Candidate n.toShape → Prop) (T : ℝ≥0∞) (hT : T ≤ εmsg) :
    Spec (Verifier.Sets.keccakFrag (variant p hp) n.depth) (Doomed (Verifier.Sets.frozen n h₀) (alive p hp n R []))
      (post p hp n h₀ R) εmsg (errE (Verifier.Sets.height (variant p hp) n.toShape)) T := by
  have hs := Verifier.Sets.frozen_stable n h₀
  have hc := Verifier.Sets.frozen_card n h₀
  have small (d : Nat) (hd : d ≤ 92) : errE d ≤ εmsg := by
    simpa [errE,div_eq_mul_inv] using
      LeanVM.Protocol.EndToEnd.Sound.discount_le 0 d (hd.trans (by decide))
  rw [Verifier.Sets.keccak_eq]
  simp only [grindingBits,grindProofOfWork,ite_true,VerifierProgram.ret_bind,VerifierProgram.bind_eq]
  refine (instanceSpec p hp n h₀ R εmsg).bind' fun inst => ?_
  by_cases hi : inst.length = (Verifier.Sets.height (variant p hp) n.toShape)
  · refine ((doomReadN (T := errE 6) hs (alive p hp n R inst) (small 6 (by decide)) 24).mono
      (fun _ h => h.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
    by_cases ho : out.length = 25
    · let carry := fun q => wireTrue p hp n.toShape (Verifier.Sets.stack n.toShape q) inst out ∧ R q
      refine ((laneSpec p hp n h₀ R hi ho).mono (fun _ h => h.2)
        (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun a => ?_
      have he : Verifier.Sets.laneArg (variant p hp) n.depth + 3 + 4 = (Verifier.Sets.height (variant p hp) n.toShape) :=
        Verifier.Sets.lane_height (variant p hp) n.depth
      have step := gkrSpec (T := T) (output := Verifier.laneClaim a out) (inputs := ([],0))
        hs hc carry (fun q => qk n.toShape (Verifier.Sets.stack n.toShape q)) (Verifier.Sets.laneArg (variant p hp) n.depth + 3)
        (hi.trans he.symm) (lane_length a out) hT
        (by simpa using small 92 (by decide))
        (by simpa using small 3 (by decide))
        (by simp only [Nat.cast_one,one_mul,errE_add]; exact small 4 (by decide))
      rw [he] at step
      refine step.bind' ?_
      rintro ⟨pt,slices⟩
      refine (Spec.ret _).mono (fun _ h => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
      have hslices := h.2.2
      rw [he] at hslices
      exact hslices
    · exact Spec.dead.mono (fun _ hd => ho hd.1) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hd => hi hd.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- SEP and GoodCand are frozen at the entry. Failure of any deterministic verifier
    check has no return. The two stability lemmas recover the live history predicates. -/
def keccakSpec_framed (h₀ : List Ev) (d : Verifier.Digest) (R : Verifier.Sets.Candidate n.toShape → Prop)
    (T : ℝ≥0∞) (hT : T ≤ εmsg) :
    Spec (Verifier.Sets.keccakFrag (variant p hp) n.depth)
      (fun h => n.separated h₀ ∧
        (n.good d h₀ ∨ Doomed (Verifier.Sets.frozen n h₀) (alive p hp n R []) h))
      (fun k h => n.separated h₀ ∧ (n.good d h₀ ∨ post p hp n h₀ R k h))
      εmsg (errE (Verifier.Sets.height (variant p hp) n.toShape)) T := by
  let good := n.good d h₀
  let R' := fun q => ¬ good ∧ R q
  apply ((keccakSpec p hp n h₀ R' T hT).frame (fun _ => n.separated h₀)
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
end MldsaGkr.Proof.Keccak.Sets
