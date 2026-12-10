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

def post (h₀ : List Ev) (R : Candidate n → Prop) (k : Verifier.KeccakResult) :=
  Doomed (frozen n h₀) fun q => colTrue (height n) (qk n (stack n q)) k.mid ∧
    slicesTrue (height n) (qk n (stack n q)) k.point k.slices ∧ wireTrue n (stack n q) k.inst k.out ∧ R q

def keccakSpec (h₀ : List Ev) (R : Candidate n → Prop) (T : ℝ≥0∞) (hT : T ≤ εmsg) :
    Spec (Verifier.keccakFrag n.depth) (Doomed (frozen n h₀) (alive n R []))
      (post n h₀ R) εmsg 0 T := by
  let C := frozen n h₀
  have hs := frozen_stable n h₀
  have hc := frozen_card n h₀
  have bound (d : Nat) : (2 : ℝ≥0∞)⁻¹ ^ grindingBits d * errE d ≤ εmsg := by
    simpa [errE,div_eq_mul_inv] using grindingBits_discount d
  have small (d : Nat) (hd : d ≤ 8) : errE d ≤ εmsg := by
    simpa [grindingBits_eq_zero_of_le hd] using bound d
  have hn : 8 < height n := by
    have hd : 4 ≤ n.depth := MldsaGkr.depth_ge n.val
    change 8 < n.depth+7; lia
  have work : grindingBits (height n) ≠ 0 := by
    simp only [grindingBits,securityBits, ite_eq_right (by lia : ¬height n ≤ 1)]
    have pow : 2^3 ≤ height n - 1 := by lia
    have hlog : 3 ≤ (height n - 1).log2 := (Nat.le_log2 (by lia)).mpr pow
    lia
  unfold Verifier.keccakFrag
  refine (Spec.grindPos (Post := fun _ => Doomed C (alive n R [])) work
    (fun _ h => h) (bound _)).bind' fun _ => ?_
  refine (instanceSpec n h₀ R εmsg).bind' fun inst => ?_
  by_cases hi : inst.length = height n
  · refine ((doomReadN (T := errE 6) hs (alive n R inst) (small 6 (by decide)) 24).mono
      (fun _ h => h.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
    by_cases ho : out.length = 25
    · let carry := fun q => wireTrue n (stack n q) inst out ∧ R q
      refine ((gkrSpec (T := T) hs hc carry (fun q => qk n (stack n q)) (n.depth+3) hi ho hT
        (by rw [show productBits - 1 = 46 by decide]; simpa using bound 46) (by simpa using small 3 (by decide))).mono
        (fun h hd => Doomed.mono hd.2 fun q ⟨outOk,midOk,wire,rest⟩ =>
          ⟨entry_of_zeroOn n (stack n q) hi outOk midOk wire,rest⟩)
        (fun _ _ h => h) le_rfl (by simp) le_rfl).bind' fun res => ?_
      rcases res with ⟨mids,pt,slices⟩
      dsimp only
      split
      next mid =>
        refine (Spec.ret _).mono (fun h hd => Doomed.mono hd fun q ⟨hm,hsl,hw,hR⟩ =>
          ⟨fun c hc => List.mem_singleton.mp hc ▸ hm,hsl,hw,hR⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
      next => exact Spec.fail.mono (fun _ h => h) (fun _ _ h => h) le_rfl zero_le le_rfl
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
      εmsg 0 T := by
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
    · exact Or.inr (Doomed.mono hd fun q ⟨hm,hs,hw,hR⟩ => ⟨hm,hs,hw,hg,hR⟩)

end
end MldsaGkr.Proof.Keccak
