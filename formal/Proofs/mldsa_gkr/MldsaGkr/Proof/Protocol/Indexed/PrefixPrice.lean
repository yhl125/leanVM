import MldsaGkr.Proof.Protocol.PrefixPrice
import MldsaGkr.Proof.Protocol.Indexed.ProductPrice
import MldsaGkr.Proof.Protocol.Indexed.RingPrice
import LeanVM.Protocol.EndToEnd.Front.LayoutSizes

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open MldsaGkr.Verifier (rawError Fits reads shapeFrag commitFit)
open Verifier.Sets (count_depth)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

alias Meter.commit := Protocol.Meter.commit
variable (p : Params) (hp : Wide p)

theorem oodProductBill {U} (n : Verifier.Sets.Subject (variant p hp)) (hd d) {entry}
    (O : Physical.OodStep p hp U n d entry) {fee} (rate : Meter.Rate O fee) :
    Meter.Bill (Physical.oodProductWith p hp n hd d O)
      (Protocol.Tariff.copies (Verifier.Sets.oodOps n.depth) fee ++ Tariff.product (variant p hp) n.depth) := by
  delta Physical.oodProductWith
  apply Meter.prefixRate (Verifier.Sets.oodFit _)
  · exact rate
  · intro o _
    apply Meter.noTail
    · meter_peel
      apply Meter.casesPre
      intro H
      apply Meter.anchored
      meter_peel
      delta Physical.productFromSep
      meter_peel
      apply productBill
    · exact fun _ => .ret _

def rootEntry (k : Nat) (h : List Ev) : Prop :=
  ∃ (xs : List E) (W : Word), xs.length = 4 ∧ h = xs.map Ev.read ++ [.commit (k+12) 64 W]

def initial (n : Nat) : VerifierProgram Unit := do
  shapeFrag n (depth n)
  Profiles.rootFor 17 (Profiles.layout (variant p hp)).words (Profiles.schedule (variant p hp) (depth n))

variable {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n)

theorem initialFit (ok : Verifier.Sets.validCount (variant p hp) n) :
    Fits (fun _ => True) (reads 4 ++ [.commit (depth n+12) 64]) (initial p hp n) := by
  delta initial
  rw [Verifier.Sets.root_shape (Verifier.Sets.preflight_eq _ ok)]
  exact (Verifier.Sets.shapeFit _ _).seq fun _ _ => commitFit _ _

private def header :
    Spec (readScalars 4) (fun h => h=[]) (fun xs h => xs.length=4 ∧ h=xs.map Ev.read) εmsg 0 0 := by
  apply (Opening.atStart [] (readNSuccSpec (fun _ => True) (fun _ _ _ => trivial) zero_le 3)
    (Q := fun xs h => xs.length=4 ∧ h=xs.map Ev.read) _).mono
    (fun _ h => ⟨h,trivial⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro l xs _ ha _
  exact ⟨(after_readN_ret 4 ha).2, (after_readN_ret 4 ha).1⟩

include ok in
def initialSpec :
    Spec (initial p hp n) (fun h => h=[]) (fun _ => rootEntry (depth n))
      εmsg 0 (oodError (bound p hp n) (17+depth n)) := by
  delta initial shapeFrag
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
  apply header.bind'
  intro xs
  apply (Spec.require (Post:=fun _ h => xs.length=4 ∧ h=xs.map Ev.read) (fun _ h _ => h)).bind'
  intro _
  rw [Verifier.Sets.root_shape (Verifier.Sets.preflight_eq _ ok)]
  apply Spec.commitP _ _ _ _ (raw_le (Opening.Sets.inner_outOfDomain_row p hp ((count_depth _ _).mp ok).2))
  rintro _ W ⟨len,rfl⟩ _
  exact ⟨xs,W,len,rfl⟩

theorem initialRate : Meter.Rate (initialSpec p hp ok) (rootFee (depth n) (bound p hp n)) := by
  delta initialSpec
  apply Meter.uniform
  · delta header
    meter_peel
    apply Meter.anchored
    exact Meter.runReadsSucc _ _ _ _ _ zero_le
  intro _ _ _
  apply Meter.uniform (Meter.noMoves (Opening.Priced.checkNoMove _))
  intro _ _ _
  repeat meter_cast
  exact Meter.commit le_rfl

theorem shift_cap (ok : Verifier.Sets.validCount (variant p hp) n) :
    Tariff.shift (variant p hp) (depth n) ≤ 2^64 := by
  have hi := depth_le ((count_depth _ _).mp ok).2
  have deg : (Profiles.layout (variant p hp)).degree ≤ 19155 := by cases variant p hp <;> decide
  exact (Nat.mul_le_mul deg (Nat.pow_le_pow_right (by decide : 0 < 2) hi)).trans (by decide)

/-- Separate the committed list before pricing the shift at the answer. -/
def initialOod (d : Verifier.Digest) :
    Physical.OodStep p hp (oodError (bound p hp n) (17+depth n)) (tracked p hp ok) d (rootEntry (depth n)) := by
  let μ := 17+depth n
  let pool := fun cs => Candidates μ 1 ((Soundness.SetsRom.codes p hp (depth n) 0).A) (wordOf cs 0)
  let post := fun claim h => Soundness.SetsRom.Seen p hp n h ∧
    ((tracked p hp ok).good d h ∨ ¬ (tracked p hp ok).good d h) ∧
      ∃ z y, Verifier.oodPoint μ h = some z ∧ Verifier.oodAnswer μ h = some y ∧
        claim = oodClaim (List.ofFn z) y
  have dep := ((count_depth _ _).mp ok).2
  have budget := Opening.Sets.inner_outOfDomain_row p hp dep
  have cap := ((Verifier.Sets.native_preflight _ _).mp ok).2.1
  have fixed (H : List Ev) : Spec (Verifier.Sets.oodFrag (depth n)) (fun h => h=H ∧ rootEntry (depth n) H)
      post εmsg (oodError (bound p hp n) μ) (rawError (Tariff.shift (variant p hp) (depth n))) := by
    by_cases entry : rootEntry (depth n) H
    · let S := oodSpec pool (fun _ => True) (L := bound p hp n) (by dsimp [μ]; omega)
        (fun _ _ => (Soundness.SetsRom.candidate_bound p hp dep _).1)
        (fun _ _ => (Soundness.SetsRom.candidate_bound p hp dep _).2)
        (div_card_lt_one (budget.trans (by decide))) (raw_le (shift_cap p hp ok))
      refine (Opening.atStart H S ?_).mono (fun _ h => ⟨h.1,trivial⟩)
        (fun _ _ h => h) le_rfl le_rfl le_rfl
      intro l c _ ha good
      obtain ⟨z,y,hz,rfl,rfl⟩ := Opening.Sets.at_return (d:=depth n) ha
      obtain ⟨rs,W,hr,rfl⟩ := entry
      let hist := recorded rs (depth n+12) 64 W z y []
      have eq : (rs.map Ev.read ++ [.commit (depth n+12) 64 W]) ++
          (Opening.drawLog z ++ [.read y]) = hist := by
        dsimp only [hist]
        delta recorded Opening.drawLog
        simp
      rw [eq] at good ⊢
      obtain ⟨z',y',claim,_,_,sep⟩ := good
      have weight := congrArg Prod.fst claim
      change eqEval z = eqEval z' at weight
      have separated : OodSep (Soundness.SetsRom.rootList p hp n hist) z := by
        rw [Soundness.SetsRom.rootList_eq p hp ok]
        intro a ha b hb hab
        simpa only [stackAt,weight] using sep a ha b hb hab
      obtain ⟨⟨pt,hpt,he⟩,hy⟩ := Soundness.SetsRom.recorded_data hr hz (depth n+12) 64 W y []
      exact ⟨⟨cap,rs,_,_,W,z,y,[],hr,hz,rfl,separated⟩,Classical.em _,pt,y,hpt,hy,
        congrArg (fun xs => oodClaim xs y) he.symm⟩
    · exact Spec.dead.mono (fun _ h => entry h.2) (fun _ _ h => h) le_rfl zero_le le_rfl
  exact (Spec.exPre fixed).mono (fun h hE => ⟨h,rfl,hE⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

theorem outOfDomain_rate (d) :
    Meter.Rate (initialOod p hp ok d) (Tariff.shift (variant p hp) (depth n)) := by
  delta initialOod
  meter_peel
  apply Meter.casesPre
  intro H
  meter_split
  · intro _
    meter_peel
    apply Meter.anchored
    delta oodSpec
    apply Meter.congr
    apply Meter.mono
    apply Meter.uniform (Meter.noMoves (noMoves_sampleN _))
    intro _ _ _
    exact Meter.noTail (Meter.read _ le_rfl) fun _ => .ret _
  · intro _
    meter_peel
    exact Meter.dead

end
end MldsaGkr.Proof.Protocol.Indexed
