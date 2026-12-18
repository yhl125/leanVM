import MldsaGkr.Verifier.ShapeLedger
import MldsaGkr.Soundness.Rooted
import MldsaGkr.Soundness.Front
import MldsaGkr.Soundness.Opening
import MldsaGkr.Soundness.Rom

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal

theorem claims_ok (n : Nat) (s : Schedule (depth n)) (d : Verifier.Digest) :
    RetOK (fun cs : List StackClaim => cs.length = 3 ∧ ∀ c ∈ cs, IsMultiaffine (16+depth n) c.1)
      (front n s d) := by
  unfold front
  exact RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ =>
    MldsaGkr.Proof.Opening.reduced_claims n _ d

noncomputable def finish {n s d} (hs : Checked (depth n) s) (cs : List StackClaim) :
    Spec (openingG s cs) (ready s d cs)
      (fun _ h => TraceGood n s d h) εmsg (eBatchOf 3 s.ℓ₀) 0 := by
  let pre := fun (H h : List Ev) => h=H ∧ ready s d cs H
  have fixed (H : List Ev) : Spec (openingG s cs) (pre H) (fun _ h => TraceGood n s d h)
      εmsg (eBatchOf 3 s.ℓ₀) 0 := by
    by_cases entry : ready s d cs H
    · obtain ⟨ha,seen,hpre⟩ := entry
      obtain ⟨len,multi⟩ := claims_ok n s d H cs ha
      let S := stackedSpec hs cs multi (badCandidate n s d H)
      apply (MldsaGkr.Proof.Opening.atStart (Q := fun _ h => TraceGood n s d h) H S _).mono (Pre' := pre H) (fun _ he => ⟨he.1,he.1.symm ▸ hpre⟩)
        (fun _ _ h => h) le_rfl (by rw [len]; rfl) le_rfl
      intro l tr _ ht post tr' he
      change ((front n s d).bind _).after (H++l) = _ at he
      rw [after_bind_append _ ha] at he
      have reached := after_bind_of_after (fun t : WhirTrace => ret (true,t)) (openingG s cs) l ht
      change ((openingG s cs).bind (fun t => ret (true,t))).after l = some (.ret (true,tr')) at he
      rw [he] at reached
      obtain rfl : tr' = tr := congrArg Prod.snd (VerifierProgram.ret.inj (Option.some.inj reached))
      rw [seen.bad_append l]
      exact post
    · exact Spec.dead.mono (fun _ h => entry h.2) (fun _ _ h => h) le_rfl zero_le le_rfl
  exact (Spec.exPre fixed).mono (fun h e => ⟨h,rfl,e⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

theorem soundProgram (n s d) : program n s d = (front n s d).bind
    (fun cs => (openingG s cs).bind fun _ => ret true) := by
  unfold program programG
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]

noncomputable def finishBool {n s d} (hs : Checked (depth n) s) (cs : List StackClaim) :
    Spec ((openingG s cs).bind fun _ => ret true) (ready s d cs)
      (fun b h => b=false ∨ TraceGood n s d h) εmsg (eBatchOf 3 s.ℓ₀) 0 :=
  (finish hs cs).bind fun _ => (Spec.ret true).mono (fun _ h => Or.inr h) (fun _ _ h => h)
    le_rfl le_rfl le_rfl

noncomputable def soundSpec {n} (hh : Hdr n (depth n)) {s} (hs : Checked (depth n) s) (d : Verifier.Digest) :
    Spec (program n s d) (fun h => h=[]) (fun b h => b=false ∨ TraceGood n s d h) εmsg 0 0 :=
  ((frontSpec hh hs d).bind (finishBool hs)).congr (soundProgram n s d).symm

noncomputable def closedSpec (n : Nat) (s : Schedule (depth n)) (d : Verifier.Digest) :
    Spec (program n s d) (fun _ => False) (fun b h => b=false ∨ TraceGood n s d h) εmsg 0 0 := by
  classical
  by_cases ok : Hdr n (depth n) ∧ Checked (depth n) s
  · exact closeRoot (soundSpec ok.1 ok.2 d)
  · exact Spec.dead

/-- A group certificate only needs a potential where the group rule can fire. -/
def groupAt (P : VerifierProgram Bool) (h : List Ev) :=
  P.Reachable h ∧ Boundary h ∧ ∃ q, P.after h = some q ∧ Verifier.StartsGroup q

open Classical in
noncomputable def onGroups {P G} (C : CertG P G) : CertG P G where
  D := C.D
  ε h := if groupAt P h then C.ε h else 0
  read := C.read
  grind := C.grind
  commit := C.commit
  group {h q} hr hb ha start hd := by
    have live := start
    have flag : Verifier.StartsGroup q := by
      rcases live with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> trivial
    rw [ite_eq_left (show groupAt _ h from ⟨hr,hb,q,ha,flag⟩)]
    exact C.group hr hb ha start hd
  final := C.final

noncomputable def cert (n : Nat) (s : Schedule (depth n)) (d : Verifier.Digest) :=
  onGroups (closedSpec n s d).toCertG

theorem cert_le {n s d} (h) : (cert n s d).ε h ≤ Spec.certε (closedSpec n s d) h := by
  simp only [cert,onGroups,Spec.toCertG]
  split
  · exact le_rfl
  · exact zero_le

theorem cert_start {n s d} (hh : Hdr n (depth n)) (hs : Checked (depth n) s) : (cert n s d).D [] := by
  change (closedSpec n s d).D [] []
  unfold closedSpec
  rw [dite_eq_left ⟨hh,hs⟩]
  exact (soundSpec hh hs d).start_D [] rfl

theorem cert_uncapped {n s d} (hh : Hdr n (depth n)) (hs : Checked (depth n) s) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ grindBits h * (cert n s d).ε h ≤ εmsg := by
  refine le_trans (mul_le_mul_right (cert_le h) _) ?_
  unfold closedSpec
  rw [dite_eq_left ⟨hh,hs⟩]
  exact rooted_discount (soundSpec hh hs d) h

noncomputable def candidateCert {n s} (hs : Checked (depth n) s) (d : Verifier.Digest) :
    CertG (program n s d) (GoodCand n s d) where
  D := (cert n s d).D
  ε := (cert n s d).ε
  read := (cert n s d).read
  grind := (cert n s d).grind
  commit := (cert n s d).commit
  group := (cert n s d).group
  final hr ha hd := goodCand_of_trace hs ha ((cert n s d).final hr ha hd)

end MldsaGkr
