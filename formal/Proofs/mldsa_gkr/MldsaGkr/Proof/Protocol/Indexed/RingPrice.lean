import MldsaGkr.Proof.Protocol.RingPrice
import MldsaGkr.Proof.Protocol.Indexed.Tariff
import MldsaGkr.Proof.Protocol.Indexed.PriceTactics
import MldsaGkr.Soundness.SetsRom.Selection
import MldsaGkr.Soundness.SetsRom.OpeningPrices

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (rawError ringAFrag ringBFrag slices claimA RingResult ringOps)
open Verifier.Sets (count_depth laneHeight)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

alias Meter.discountRate := Protocol.Meter.discountRate

variable (p : Params) (hp : Wide p) {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n)

-- Record the four reads and the commitment along with separation. The winner,
-- point, answer and good-candidate predicate are those of the verifier.
def tracked : Verifier.Sets.Subject (variant p hp) :=
  { Verifier.Sets.subject (variant p hp) n ok with separated := Soundness.SetsRom.Seen p hp n }

abbrev bound (n : Nat) := (Profiles.schedule (variant p hp) (depth n)).ℓ₀

theorem ring_cap (ok : Verifier.Sets.validCount (variant p hp) n) : rawError (6*bound p hp n) ≤ εmsg := by
  have h : 513*bound p hp n ≤ 2^64 :=
    (Soundness.SetsRom.initial_bounds p hp ((count_depth _ _).mp ok).2).2
  exact raw_le (by omega)

private theorem ring_error (l : Nat) : (l : ℝ≥0∞)*(2/Fintype.card E) = rawError (2*l) := by
  delta rawError
  simp only [Nat.cast_mul,Nat.cast_ofNat,ENNReal.div_eq_inv_mul]
  ac_rfl

def claimsFalse (n : Nat) (d : Verifier.Digest) (cs : List StackClaim) (h : List Ev) :=
  ∀ q ∈ Soundness.SetsRom.rootList p hp n h, Soundness.SetsRom.badCandidate p hp n d h q →
    ∃ c ∈ cs, ¬ StackClaim.Holds (17+depth n) c q

private theorem ring_pre (H : List Ev) (d : Verifier.Digest) (ra rb : List E) (sa sb : Fin 64 → E)
    (fail : (tracked p hp ok).good d H ∨ Physical.finalDoom p hp (tracked p hp ok) H ra rb sa sb)
    (h : List Ev) :
    RingPre (Verifier.Sets.oodLeft (variant p hp) n H)
      (fun q => Soundness.SetsRom.badCandidate p hp n d H q ∧ slices (laneHeight (variant p hp) (depth n)) rb q = sb)
      (slices (depth n+11) ra) sa h := by
  rintro q pick ⟨⟨bad,hB⟩,hA⟩
  have win := (Soundness.SetsRom.winner_is p hp (n:=n) (h:=H) (q:=q)).mpr pick
  rcases fail with good | fail
  · obtain ⟨q',hq',hg⟩ := (Soundness.SetsRom.goodCand_iff p hp n d H).mp
      ((Soundness.SetsRom.subject_good p hp ok).mp good)
    obtain rfl := Option.some.inj (((Soundness.SetsRom.winner_is p hp).mpr hq').symm.trans win)
    exact (Soundness.SetsRom.badCandidate_iff p hp n d H _).mp bad ⟨pick,hg⟩
  · apply fail q win ⟨hA,hB,?_⟩
    delta Verifier.Sets.oodLeft at pick
    cases hz : Verifier.oodPoint (17+depth n) H <;> cases hy : Verifier.oodAnswer (17+depth n) H <;>
      rw [hz,hy] at pick <;> first | contradiction | exact ⟨_,_,hz,hy,pick.2.1⟩

/-- Both switches and the three-claim batch use the same group. Each contributes
    twice the root list bound. The outside claim excludes unselected columns. -/
def ring_pair (d : Verifier.Digest) (H : List Ev) (ra rb : List E) (sa sb : Fin 64 → E) (o : StackClaim)
    (lr : ra.length = 17+depth n) (kr : rb.length = laneHeight (variant p hp) (depth n)+6) :
    Spec (Physical.ringClaims p hp (depth n) ra rb sa sb o)
      (fun h => H <+: h ∧ Physical.savedBy p hp (tracked p hp ok) o H ∧ Soundness.SetsRom.Seen p hp n H ∧
        ((tracked p hp ok).good d H ∨ Physical.finalDoom p hp (tracked p hp ok) H ra rb sa sb))
      (fun cs h => Soundness.SetsRom.Seen p hp n h ∧ claimsFalse p hp n d cs h)
      εmsg (rawError (6*bound p hp n)) (eBatchOf 3 (bound p hp n)) := by
  let S := Verifier.Sets.oodLeft (variant p hp) n H
  let bad := Soundness.SetsRom.badCandidate p hp n d H
  let A := fun a q => StackClaim.Holds (17+depth n) (claimA a) q
  let B := fun b q => StackClaim.Holds (17+depth n) (Verifier.Sets.claimB (variant p hp) (depth n) b) q
  let z := slices (μ := 17+depth n) (laneHeight (variant p hp) (depth n)) rb
  let l := bound p hp n
  have sub : S ⊆ Soundness.SetsRom.rootList p hp n H := by
    dsimp only [S]
    delta Verifier.Sets.oodLeft
    cases Verifier.oodPoint (17+depth n) H <;> cases Verifier.oodAnswer (17+depth n) H <;>
      first | exact Set.empty_subset _ | exact fun _ h => h.1
  have cap := (count_depth _ _).mp ok
  have size := Soundness.SetsRom.candidate_bound p hp cap.2 (wordOf (commits H) 0)
  rw [Soundness.SetsRom.rootList_eq p hp ok] at sub
  have small : (l : ℝ≥0∞)*(2/Fintype.card E) < 1 := by
    have limit : 513*l ≤ 2^64 := (Soundness.SetsRom.initial_bounds p hp cap.2).2
    rw [ring_error]
    apply div_card_lt_one
    omega
  have left : Spec (ringAFrag ra (List.ofFn sa))
      (RingPre S (fun q => bad q ∧ z q = sb) (slices (depth n+11) ra) sa)
      (RingPost S (fun q => bad q ∧ z q = sb) A) εmsg (rawError (6*l)) (rawError (4*l)) := by
    refine (ringSpec _ _ _ _ _ (L₀:=l) (Opening.Sets.placedA lr sa) (size.1.subset sub)
      ((Set.ncard_le_ncard sub size.1).trans size.2) small).mono
      (fun _ h => h) (fun _ _ h => h) le_rfl ?_ le_rfl
    rw [ring_error,raw_add,show 2*l+4*l=6*l by omega]
  have right (a : RingResult) : Spec (ringBFrag rb (List.ofFn sb))
      (RingPre S (fun q => bad q ∧ A a q) z sb)
      (RingPost S (fun q => bad q ∧ A a q) B) εmsg (rawError (4*l)) (eBatchOf 3 l) := by
    refine (ringSpec _ _ _ _ _ (L₀:=l) (Opening.Sets.placedB p hp kr sb) (size.1.subset sub)
      ((Set.ncard_le_ncard sub size.1).trans size.2) small).mono
      (fun _ h => h) (fun _ _ h => h) le_rfl ?_ le_rfl
    rw [ring_error]
    change rawError (2*l) + rawError (2*l) ≤ rawError (4*l)
    rw [raw_add,show 2*l+2*l=4*l by omega]
  let frame := fun h => H <+: h ∧ Physical.savedBy p hp (tracked p hp ok) o H ∧ Soundness.SetsRom.Seen p hp n H
  have stable : ∀ h t, frame h → frame (h++t) := fun _ _ h => ⟨h.1.trans (List.prefix_append ..),h.2⟩
  delta Physical.ringClaims
  apply ((left.frame frame stable).mono (fun h pre =>
    ⟨⟨pre.1,pre.2.1,pre.2.2.1⟩,ring_pre p hp ok H d ra rb sa sb pre.2.2.2 h⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
  intro a
  apply (((right a).frame frame stable).mono (fun _ pre =>
    ⟨pre.1,fun q pick h => pre.2 q pick ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
  intro b
  apply (Spec.ret _).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
  rintro _ ⟨⟨⟨t,rfl⟩,⟨pt,y,hpt,hy,rfl⟩,seen⟩,post⟩
  obtain ⟨seen',_,root⟩ := seen.append t
  refine ⟨seen',?_⟩
  delta claimsFalse
  rw [seen.bad_append d t,root,Opening.Sets.stackClaims_eq]
  intro q hq hb
  by_cases pick : q ∈ S
  · by_cases ha : A a q
    · exact ⟨_,List.mem_cons_self,fun h => post q pick ⟨⟨hb,ha⟩,h⟩⟩
    · exact ⟨_,.tail _ (.head _),ha⟩
  · obtain ⟨pt',hz,sep⟩ := seen.separated
    change Verifier.oodPoint (17+depth n) H = some pt at hpt
    change Verifier.oodAnswer (17+depth n) H = some y at hy
    obtain rfl := Option.some.inj (hz.symm.trans hpt)
    refine ⟨_,.tail _ (.tail _ (.head _)),not_holds_of_not_mem sep hq ?_⟩
    dsimp only [S] at pick
    delta Verifier.Sets.oodLeft at pick
    rw [hz,hy] at pick
    exact pick

def joinSpec (d : Verifier.Digest) (v : SliceData) :
    Spec (actualRings p hp (depth n) v) (Physical.sliceStateOf p hp (tracked p hp ok) d v)
      (fun cs h => Soundness.SetsRom.Seen p hp n h ∧ claimsFalse p hp n d cs h)
      εmsg (rawError (6*bound p hp n)) (eBatchOf 3 (bound p hp n)) := by
  rcases v with ⟨o,ra,sa,rb,sb⟩
  by_cases shape : ra.length=17+depth n ∧ sa.length=64 ∧ rb.length=laneHeight (variant p hp) (depth n)+6 ∧ sb.length=64
  · obtain ⟨lr,ls,kr,ks⟩ := shape
    have eq : actualRings p hp (depth n) (o,ra,sa,rb,sb) =
        Physical.ringClaims p hp (depth n) ra rb (sliceMsg sa) (sliceMsg sb) o := by
      have al : List.ofFn (sliceMsg sa) = sa := ofFn_getD ls
      have bl : List.ofFn (sliceMsg sb) = sb := ofFn_getD ks
      delta actualRings Physical.ringClaims
      rw [al,bl]
    exact (Spec.exPre (fun H => (ring_pair p hp ok d H ra rb (sliceMsg sa) (sliceMsg sb) o lr kr).congr eq.symm)).mono
      (fun _ h => h.2.2.2.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · apply Spec.dead.mono _ (fun _ _ h => h) le_rfl zero_le le_rfl
    rintro _ ⟨lr,ls,kr,ks,_⟩
    exact shape ⟨lr,ls,kr,ks⟩

theorem joinBill (d v) : Meter.Bill (joinSpec p hp ok d v) pairCosts := by
  apply Meter.noMoves
  rcases v with ⟨o,ra,sa,rb,sb⟩
  delta actualRings ringAFrag ringBFrag ringSwitch
  exact ((noMoves_sampleN _).bind (fun _ => .ret _)).bind fun _ =>
    ((noMoves_sampleN _).bind (fun _ => .ret _)).bind fun _ => .ret _

end
end MldsaGkr.Proof.Protocol.Indexed
