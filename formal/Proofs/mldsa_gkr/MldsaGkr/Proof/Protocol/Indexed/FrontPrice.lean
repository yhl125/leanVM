import MldsaGkr.Soundness.SetsRom.Rom
import MldsaGkr.Proof.Sets.Interactive
import MldsaGkr.Soundness.Interactive
import MldsaGkr.Soundness.SetsRom.Rooted
import MldsaGkr.Proof.Opening.Sets.Entry
import MldsaGkr.Proof.Protocol.FrontPrice
import MldsaGkr.Proof.Protocol.Indexed.FrontLengths
import MldsaGkr.Proof.Protocol.Indexed.KeccakMiddlePrice
import MldsaGkr.Proof.Protocol.Indexed.PrefixPrice
import MldsaGkr.Proof.Protocol.Indexed.LinearPrice

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Profiles (Variant layout)
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

open GadgetLayer FixedProjection TerminalDraw
open Verifier.Sets (Kind)
variable (v : Variant)
private theorem family_bound {p h : Nat} (he : p=4+h) (fs : List Kind) :
    Physical.familyHead v p h fs ≤ rawError (familyStart v p fs) := by
  cases fs with
  | nil => exact le_rfl
  | cons f _ =>
    cases f <;> simp only [Physical.familyHead,familyStart,Physical.familyLead,Physical.Family.live,High,
      show Kind.extra .sixteen = 4 by rfl, show Kind.extra .eight = 3 by rfl,
      show Kind.extra .single = 0 by rfl, show Kind.extra .pointwise = 1 by rfl,
      show Nat.clog 2 74 = 7 by decide, show Nat.clog 2 51 = 6 by decide] <;>
      apply le_of_eq <;> congr 1 <;> omega

private def familySteps (p : Nat) (fs : List Kind) := fs.flatMap (fun f => Verifier.Sets.familyOps v p f)
private def pairSteps (p : Nat) := Verifier.Sets.oodOps p ++ Verifier.Sets.productPlan v p
private def rowSteps (p : Nat) := Verifier.Sets.rowOps v p ++ Verifier.Sets.keccakOps v p
private def dataSteps (p : Nat) := pairSteps v p ++ (rowSteps v p ++ familySteps v p Physical.families)
def coverSteps (p : Nat) := dataSteps v p ++ Verifier.Sets.linearOps v p
theorem reduce_cover (p : Nat) : Verifier.Sets.reduceOps v p = coverSteps v p ++ ringOps ++ ringOps := by
  delta Verifier.Sets.reduceOps coverSteps dataSteps pairSteps rowSteps familySteps Physical.families Verifier.Sets.families
  simp [List.append_assoc]

private theorem lengths {p : Nat} (lo : 4≤p) (fee : Nat) :
    (pairFees v p fee).length=(pairSteps v p).length ∧ (rowFees v p).length=(rowSteps v p).length ∧
    (dataFees v p fee).length=(dataSteps v p).length := by
  have fam (fs) : (familyFees v p fs).length=(familySteps v p fs).length := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      rw [familyFees,List.length_append,family_len,ih]
      simp [familySteps]
  simp [dataFees,pairFees,rowFees,fam,
    dataSteps,pairSteps,rowSteps,Protocol.Tariff.copies,
    row_len,product_len,keccak_len v lo]

private theorem pairFit (p : Nat) : Fits (fun _ => True) (pairSteps v p)
    (do let o ← Verifier.Sets.oodFrag p; let out ← Verifier.Sets.productFrag v p; return (o,out)) :=
  (Verifier.Sets.oodFit p).seq fun _ _ => (Verifier.Sets.productFit v p).lastSeq fun _ _ => Fits.pure _ trivial

variable (P : Params) (hP : Wide P)

private theorem rowPairFit (p : Nat) (β cs) : Fits (fun _ => True) (rowSteps (variant P hP) p) (Physical.rowKeccak P hP p β cs) :=
  (Verifier.Sets.rowFit ..).seq fun _ _ => (Verifier.Sets.keccakFit (variant P hP) p).lastSeq fun _ _ => Fits.pure _ trivial

private theorem dataFit (p : Nat) (lo : 4≤p) : Fits (fun _ => True) (dataSteps (variant P hP) p) (Physical.frontData P hP p) := by
  delta Physical.frontData dataSteps
  refine (pairFit (variant P hP) p).seq ?_
  rintro ⟨o,β,cs⟩ _
  refine (rowPairFit P hP p β cs).seq ?_
  rintro ⟨os,k⟩ _
  exact (mapFit (fun f => Verifier.Sets.gadgetFit (variant P hP) p lo f) Physical.families).lastSeq fun _ _ => Fits.pure _ trivial

theorem coverFit (n p : Nat) (lo : 4≤p) (d) : Fits (fun _ => True) (coverSteps (variant P hP) p) (Physical.toRingA P hP n p d) := by
  delta Physical.toRingA coverSteps
  refine (dataFit P hP p lo).seq ?_
  rintro ⟨o,os,k,vs⟩ _
  exact (Verifier.Sets.linearFit (variant P hP) n p d os k vs).lastSeq fun ⟨_,_⟩ _ => Fits.pure _ trivial

private theorem rowPairBill (n : Verifier.Sets.Subject (variant P hP)) {T hT} (le : T ≤ rawError (n.depth+21)) (hp : n.depth ≤ 23) (d base β cs shape) :
    Meter.Bill (Physical.rowKeccakSpec P hP n T hT hp d base β cs shape) (rowFees (variant P hP) n.depth) := by
  delta Physical.rowKeccakSpec rowFees
  refine Meter.seq (Verifier.Sets.rowFit ..) (row_len _ _) ?_ ?_
  · meter_peel
    apply rowBill P hP
  · intro os _
    apply Meter.noTail
    · meter_peel
      apply framedKeccakBill P hP _ le
    · exact fun _ => .ret _

private theorem familyInputsBill (n : Verifier.Sets.Subject (variant P hP)) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 23) (d base fs keep) :
    Meter.Bill (Physical.familyInputsSpec (variant P hP) n (h:=h) he (by lia) d base fs keep) (familyFees (variant P hP) n.depth fs) := by
  induction fs generalizing keep with
  | nil => exact Meter.noMoves (.ret _)
  | cons f fs ih =>
    rw [familyFees]
    unfold Physical.familyInputsSpec
    dsimp only []
    meter_cast
    refine Meter.seq (Verifier.Sets.gadgetFit (variant P hP) n.depth (by lia) f) (family_len _ _ _ _) ?_ ?_
    · meter_peel
      exact familyBill (variant P hP) (family_bound _ he fs) n he (by lia) ..
    · rintro ⟨c,vs⟩ _
      apply Meter.noTail
      · meter_peel
        apply ih
      · exact fun _ => .ret _

private theorem dataBill (n : Verifier.Sets.Subject (variant P hP)) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 23)
    (d) {U entry} (O : Physical.OodStep P hP U n d entry) {fee} (rate : Meter.Rate O fee) :
    Meter.Bill (Physical.frontDataWith P hP n (h:=h) he hp d O) (dataFees (variant P hP) n.depth fee) := by
  have lo : 4 ≤ n.depth := by lia
  delta Physical.frontDataWith dataFees
  refine Meter.seq (pairFit (variant P hP) n.depth) (lengths (variant P hP) lo fee).1 ?_ ?_
  · apply Meter.retOK
    exact oodProductBill P hP _ _ _ _ rate
  · rintro ⟨o,β,cs⟩ _
    dsimp only []
    meter_split
    · intro shape
      refine Meter.seq (rowPairFit P hP n.depth β cs) (lengths (variant P hP) lo fee).2.1 ?_ ?_
      · meter_peel
        apply Meter.casesPre
        intro base
        meter_peel
        meter_peel
        apply Meter.retOK
        apply rowPairBill P hP n (family_bound _ he Physical.families)
      · rintro ⟨os,k⟩ _
        apply Meter.noTail
        · meter_peel
          apply Meter.casesPre
          intro base
          meter_peel
          meter_peel
          apply Meter.retOK
          apply familyInputsBill P hP _ he hp
        · exact fun _ => .ret _
    · intro _
      meter_peel
      exact Meter.dead

theorem coverBill {T t hT} (le : T ≤ rawError t) (n : Verifier.Sets.Subject (variant P hP)) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 23)
    (d) {U entry} (O : Physical.OodStep P hP U n d entry) {fee} (rate : Meter.Rate O fee) :
    Meter.Bill (Physical.coverageWith P hP T hT n (h:=h) he hp d O) (coverFees (variant P hP) n.depth fee t) := by
  have lo : 4 ≤ n.depth := by lia
  delta Physical.coverageWith coverFees
  refine Meter.seq (dataFit P hP n.depth (by lia)) (lengths (variant P hP) lo fee).2.2 ?_ ?_
  · apply Meter.retOK
    exact dataBill P hP n he hp d O rate
  · rintro ⟨o,os,k,vs⟩ _
    dsimp only []
    meter_split
    · rintro ⟨ho,hk,hv⟩
      apply Meter.noTail
      · meter_peel
        apply Meter.casesPre
        intro base
        meter_peel
        meter_peel
        apply linearBill P hP le
      · exact fun ⟨_,_⟩ => .ret _
    · intro _
      meter_peel
      exact Meter.dead

theorem coverLength {p fee t : Nat} (lo : 4≤p) : (coverFees (variant P hP) p fee t).length = (coverSteps (variant P hP) p).length := by
  simp only [coverFees,coverSteps,List.length_append,(lengths (variant P hP) lo fee).2.2,linear_len (variant P hP)]

open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Sound
open Proof.Opening (Priced queryCount priceClass priceClass_append priceKey)
open Verifier.Sets (count_depth preflight_eq)
open scoped ENNReal

variable {n : Nat} (ok : Verifier.Sets.validCount (variant P hP) n) (x : Verifier.Digest)

theorem front_split (n : Nat) (d : Verifier.Digest) :
    Soundness.SetsRom.front P hP n d =
      ((initial P hP n).bind fun _ => Physical.toRingA P hP n (depth n) d).bind (actualRings P hP (depth n)) := by
  delta Soundness.SetsRom.front Verifier.Sets.front initial
  rw [reduce_split]
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc]

private theorem front_shape {h cs} (ok : Verifier.Sets.validCount (variant P hP) n)
    (hr : (Soundness.SetsRom.front P hP n x).Reachable h)
    (ha : (Soundness.SetsRom.front P hP n x).after h = some (.ret cs)) :
    ShapeOK₀ (17+depth n) 1 (commits h) := by
  obtain ⟨_,hop,F⟩ := (Verifier.Sets.frontFit (preflight_eq _ ok) x).history ha
  cases F
  have shape := shapesOf h
  rw [show h.map EvOp = Profiles.prefixOpsFor (variant P hP) (depth n) by simpa using hop] at shape
  have no (k : Nat) : (reads k).filterMap Op.commitShape = [] ∧
      (Verifier.draws k).filterMap Op.commitShape = [] := by
    constructor <;> apply List.filterMap_eq_nil_iff.mpr <;> intro o ho <;>
      obtain rfl := List.eq_of_mem_replicate ho <;> rfl
  have skip : ((Profiles.exchanges (variant P hP) (depth n)).flatMap Profiles.Exchange.ops).filterMap
      Op.commitShape = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro o ho
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp ho
    obtain ⟨ls,hl,ho⟩ := List.mem_flatten.mp he
    obtain rfl := List.eq_of_mem_replicate hl
    rcases List.mem_append.mp ho with h|h <;> obtain rfl := List.eq_of_mem_replicate h <;> rfl
  simp only [Profiles.prefixOpsFor,Profiles.headOps,List.filterMap_append,skip,(no _).1,(no _).2,
    List.nil_append,List.append_nil] at shape
  change [(depth n+12,64)] = _ at shape
  have len := congrArg List.length shape
  rw [List.length_map] at len
  obtain ⟨⟨ht,w,W⟩,hw⟩ := List.length_eq_one_iff.mp len.symm
  simp only [hw,List.map_singleton,List.cons.injEq,Prod.mk.injEq,and_true] at shape
  obtain ⟨rfl,rfl⟩ := shape
  refine ⟨len.symm, W, ?_, shaped hr (depth n+12,64,W) (by simp [hw])⟩
  rw [hw]
  change some (depth n+12,64,W) = some (17+depth n-6+1,64,W)
  rw [show 17+depth n-6+1 = depth n+12 by omega]

def ready (n : Nat) (d : Verifier.Digest) (cs : List StackClaim) (h : List Ev) :=
  (Soundness.SetsRom.front P hP n d).after h = some (.ret cs) ∧ Soundness.SetsRom.Seen P hP n h ∧
    StackedPre (17+depth n) 1 ((Soundness.SetsRom.codes P hP (depth n) 0).A) cs
      (Soundness.SetsRom.badCandidate P hP n d h) (commits h)

def frontSpec (ok : Verifier.Sets.validCount (variant P hP) n) (d : Verifier.Digest) :
    Spec (Soundness.SetsRom.front P hP n d) (fun h => h=[]) (ready P hP n d)
      εmsg 0 (eBatchOf 3 (bound P hP n)) := by
  have lo := depth_ge n
  have hi := Proof.Sets.depth_le ((count_depth _ _).mp ok).2
  have split : (tracked P hP ok).depth = 4+(depth n-4) := by change depth n = _; omega
  let cov := Physical.coverageWith P hP _ (ring_cap P hP ok) (tracked P hP ok) split (by omega)
    d (initialOod P hP ok d)
  let spec := (((initialSpec P hP ok).bind' fun _ => cov).bind' (joinSpec P hP ok d)).congr
    (front_split P hP n d).symm
  apply (Opening.atStart [] spec _).mono (fun _ hr => ⟨hr,hr⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro l cs hr ha post
  simp only [List.nil_append] at post ⊢
  refine ⟨ha,post.1,front_shape P hP d ok (reach_nil_iff.mp hr) ha,?_⟩
  rw [← Soundness.SetsRom.rootList_eq P hP ok]
  exact post.2

theorem frontBill : Meter.Bill (frontSpec P hP ok x) (frontCosts (variant P hP) (depth n) (bound P hP n)) := by
  have lo := depth_ge n
  let fit := (initialFit P hP ok).seq fun _ _ => coverFit P hP n (depth n) lo x
  delta frontSpec frontCosts
  meter_peel
  apply Meter.anchored
  apply Meter.congr
  apply Meter.seq fit
  · simp only [List.length_append,List.length_replicate,coverLength P hP lo]
    rfl
  · apply Meter.prefixRate (initialFit P hP ok) (initialRate P hP ok)
    intro _ _
    apply coverBill P hP le_rfl
    exact outOfDomain_rate P hP ok x
  · exact fun v _ => joinBill P hP ok x v

theorem front_price : Meter.Bill (frontSpec P hP ok x)
    (Profiles.fees (variant P hP) (depth n) (bound P hP n)) :=
  profileBill (Verifier.Sets.frontFit (preflight_eq _ ok) x)
    (covered_all _ ((count_depth _ _).mp ok).2) (frontBill P hP ok x)

/-- Generic entry point at the physical coverage interface. The concrete entry above
    discharges separation, history tracking and the out-of-domain rate together. -/
theorem fixedCoverageBill {L fee T t hT} (le : T ≤ rawError t)
    (O : Verifier.Sets.OodSeparation (variant P hP) L n x) (rate : Meter.Rate O.step fee) :
    Meter.Bill (Physical.fixedCoverage P hP L n ok x O T hT)
      (coverFees (variant P hP) (depth n) fee t) := by
  delta Physical.fixedCoverage
  apply coverBill P hP le
  exact Meter.mono rate

open Proof.Interactive

theorem claims_ok (n : Nat) (d : Verifier.Digest) :
    RetOK (fun cs : List StackClaim => cs.length = 3 ∧ ∀ c ∈ cs, IsMultiaffine (17+depth n) c.1)
      (Soundness.SetsRom.front P hP n d) :=
  RetOK.bind_true fun _ => RetOK.bind_true fun _ => Opening.Sets.reduced_claims P hP n _ d

include ok in
def finish (cs : List StackClaim) :
    Spec (Soundness.SetsRom.openingG P hP (depth n) cs) (ready P hP n x cs)
      (fun _ h => Soundness.SetsRom.TraceGood P hP n x h) εmsg (eBatchOf 3 (bound P hP n)) 0 := by
  let pre := fun (H h : List Ev) => h=H ∧ ready P hP n x cs H
  have fixed (H : List Ev) : Spec (Soundness.SetsRom.openingG P hP (depth n) cs) (pre H)
      (fun _ h => Soundness.SetsRom.TraceGood P hP n x h) εmsg (eBatchOf 3 (bound P hP n)) 0 := by
    by_cases entry : ready P hP n x cs H
    · obtain ⟨ha,seen,hpre⟩ := entry
      obtain ⟨len,multi⟩ := claims_ok P hP n x H cs ha
      let S := Soundness.SetsRom.stackedSpec P hP ((count_depth _ _).mp ok).2 cs multi
        (Soundness.SetsRom.badCandidate P hP n x H)
      apply (Opening.atStart (Q := fun _ h => Soundness.SetsRom.TraceGood P hP n x h) H S _).mono
        (Pre' := pre H) (fun _ he => ⟨he.1,he.1.symm ▸ hpre⟩)
        (fun _ _ h => h) le_rfl (by rw [len]; rfl) le_rfl
      intro l tr _ ht post
      apply (Soundness.SetsRom.trace_iff P hP ok x _).mpr
      intro tr' he
      rw [Soundness.SetsRom.program_trace P hP ok x,after_bind_append _ ha] at he
      have reached := after_bind_of_after (fun t : WhirTrace => ret (true,t))
        (Soundness.SetsRom.openingG P hP (depth n) cs) l ht
      rw [he] at reached
      obtain rfl : tr' = tr := congrArg Prod.snd (VerifierProgram.ret.inj (Option.some.inj reached))
      rw [seen.bad_append x l]
      exact post
    · exact Spec.dead.mono (fun _ h => entry h.2) (fun _ _ h => h) le_rfl zero_le le_rfl
  exact (Spec.exPre fixed).mono (fun h e => ⟨h,rfl,e⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

include ok in
theorem soundProgram : Soundness.SetsRom.program P hP n x = (Soundness.SetsRom.front P hP n x).bind
    (fun cs => (Soundness.SetsRom.openingG P hP (depth n) cs).bind fun _ => ret true) := by
  rw [← Soundness.SetsRom.program_eq_verifier,Soundness.SetsRom.program_trace P hP ok]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

include ok in
def finishBool (cs : List StackClaim) :
    Spec ((Soundness.SetsRom.openingG P hP (depth n) cs).bind fun _ => ret true) (ready P hP n x cs)
      (fun b h => b=false ∨ Soundness.SetsRom.TraceGood P hP n x h) εmsg (eBatchOf 3 (bound P hP n)) 0 :=
  (finish P hP ok x cs).bind fun _ => (Spec.ret true).mono (fun _ h => Or.inr h) (fun _ _ h => h)
    le_rfl le_rfl le_rfl

include ok in
def soundSpec :
    Spec (Soundness.SetsRom.program P hP n x) (fun h => h=[])
      (fun b h => b=false ∨ Soundness.SetsRom.TraceGood P hP n x h) εmsg 0 0 :=
  ((frontSpec P hP ok x).bind (finishBool P hP ok x)).congr (soundProgram P hP ok x).symm

def cert := (Soundness.SetsRom.closeRoot P hP (soundSpec P hP ok x)).toCertG

def candidateCert : CertG (Soundness.SetsRom.program P hP n x) (Soundness.SetsRom.GoodCand P hP n x) where
  D := (cert P hP ok x).D
  ε := (cert P hP ok x).ε
  read := (cert P hP ok x).read
  grind := (cert P hP ok x).grind
  commit := (cert P hP ok x).commit
  group := (cert P hP ok x).group
  final hr ha hd := Soundness.SetsRom.goodCand_of_trace P hP ok ha ((cert P hP ok x).final hr ha hd)

theorem finish_price (cs : List StackClaim) :
    Priced (Soundness.SetsRom.levelCap P hP (depth n)) 0 (finishBool P hP ok x cs) := by
  delta finishBool
  apply Priced.bind
  · delta finish
    apply Priced.mono
    apply (pinSpec% MldsaGkr.Soundness.WholePrice MldsaGkr.price_cases)
    intro H
    split
    · apply Priced.mono
      apply (pinSpec% MldsaGkr.Soundness.WholePrice MldsaGkr.price_anchor)
      apply Soundness.SetsRom.stacked_price
    · exact Priced.dead.mono
  · intro a l _
    exact Priced.noMove (NoMoves.ret _).noMove

/-- The profile has one trailing entry for the first opening draw. A prover
    boundary strictly after the return of the front is past that draw. -/
def charge (d i j w : Nat) : Nat :=
  let fs := Profiles.fees v d (Profiles.schedule v d).ℓ₀
  if i ≤ fs.length then fs.getD (i-1) 0 else levelCost (Profiles.schedule v d) j w

def atHistory (d : Nat) (h : List Ev) : Cursor :=
  ⟨(Profiles.fees v d (Profiles.schedule v d).ℓ₀).drop h.length,queryCount h,lastWork h,
    charge v d h.length (queryCount h) (priceClass h)⟩

private theorem step_fee {p : Nat} (s : Schedule p) (fs : List Nat) (i j : Nat) (last : Option Nat)
    (fee : Nat) (op : Verifier.Op) :
    Cursor.next s ⟨fs.drop i,j,last,fee⟩ op =
      let k := j + (if op = .query then 1 else 0)
      ⟨fs.drop (i+1),k,op.boundary,if i < fs.length then fs.getD i 0 else levelCost s k (priceKey op)⟩ := by
  delta Cursor.next
  rw [List.tail_drop]
  refine congrArg (Cursor.mk _ _ _) ?_
  apply (pinSpec% MldsaGkr.Soundness.GroupRows MldsaGkr.drop_next)

theorem cursor_snoc (d : Nat) (h : List Ev) (e : Ev) :
    atHistory v d (h++[e]) = (atHistory v d h).next (Profiles.suffixSchedule v d) (EvOp e) := by
  delta atHistory
  rw [step_fee]
  simp only [List.length_append,List.length_singleton,queryCount,List.map_append,List.map_singleton,
    List.count_append,lastWork,List.getLast?_append_cons,List.getLast?_singleton,priceClass]
  have one : [EvOp e].count .query = (if EvOp e = .query then 1 else 0) := by cases e <;> rfl
  rw [one]
  simp [charge]
  rfl

include ok in
private theorem front_map {cs h}
    (ha : (Soundness.SetsRom.front P hP n x).after h = some (.ret cs)) :
    h.map EvOp = Profiles.prefixOpsFor (variant P hP) (depth n) := by
  obtain ⟨_,ht,F⟩ := (Verifier.Sets.frontFit (preflight_eq _ ok) x).history ha
  cases F
  simpa using ht

include ok in
private theorem after_draw {H l cs}
    (run : (Soundness.SetsRom.program P hP n x).Reach [] (H++l))
    (ha : (Soundness.SetsRom.front P hP n x).after H = some (.ret cs))
    (ne : l ≠ []) (hm : EndsMove l) : 1 < l.length := by
  by_contra! small
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 from
    le_antisymm small (List.length_pos_iff.mpr ne))
  obtain ⟨q,hq⟩ := run.after_isSome
  obtain ⟨tail,ht,_⟩ := (Verifier.Sets.programFit (preflight_eq _ ok) x).history hq
  rw [List.map_append,front_map P hP ok x ha,List.append_assoc] at ht
  have hd : EvOp e = .draw := (List.cons.inj (List.append_cancel_left
    (show Profiles.prefixOpsFor (variant P hP) (depth n) ++ EvOp e :: tail =
      Profiles.prefixOpsFor (variant P hP) (depth n) ++ Op.draw ::
        whirOps (17+depth n) 0 (config (Profiles.schedule (variant P hP) (depth n))) from ht))).1
  cases e <;> contradiction

private theorem boundProgram :
    let F := frontSpec P hP ok x
    let K := finishBool P hP ok x
    ∀ {h}, ((Soundness.SetsRom.front P hP n x).bind
      (fun cs => (Soundness.SetsRom.openingG P hP (depth n) cs).bind fun _ => ret true)).Reach [] h →
      h ≠ [] → EndsMove h → (F.bind K).D [] h →
      (F.bind K).V [] h ≤ rawError (atHistory (variant P hP) (depth n) h).numerator := by
  dsimp only
  intro h hr ne hm hd
  have len := (Profiles.front_bill (variant P hP) (depth_ge n)
    (Proof.Sets.depth_le ((count_depth _ _).mp ok).2) (bound P hP n) (fun _ _ => 0)).length
  rw [List.length_append,List.length_singleton] at len
  change Spec.bindV (frontSpec P hP ok x) (finishBool P hP ok x) [] h ≤
    rawError (charge (variant P hP) (depth n) h.length (queryCount h) (priceClass h))
  have fit := Verifier.Sets.frontFit (preflight_eq _ ok) x
  have bill := front_price P hP ok x
  delta charge
  dsimp only
  rcases reach_bind_pos hr with ⟨no,run,q,ha,_,_⟩ | ⟨cs,H,l,split,rfl,run,ret,more,_⟩
  · rw [ite_eq_left ((Meter.length_fit fit ha).trans ((Nat.le_succ _).trans len.le))]
    exact (Spec.bindV_none no).le.trans (bill.bound run ne hm ((Spec.bindD_none no).mp hd))
  · have hl := Meter.ret_length fit ret
    by_cases empty : l=[]
    · subst l
      simp only [List.append_nil] at *
      rw [ite_eq_left (hl.le.trans ((Nat.le_succ _).trans len.le))]
      exact (Spec.bindV_le_at_ret run ret).trans (bill.bound run ne hm (((Spec.bindD_some split).mp hd).1 rfl))
    · rw [Spec.bindV_after split empty]
      have last := (endsMove_append empty).mp hm
      rw [← soundProgram P hP ok x] at hr
      have long := after_draw P hP ok x hr ret empty last
      rw [ite_eq_right (by rw [List.length_append]; delta bound at len; omega),priceClass_append empty]
      have zero : (H.map EvOp).count .query = 0 := by
        rw [front_map P hP ok x ret]
        simpa using Profiles.no_query (variant P hP) (depth n)
      have count : queryCount (H++l) = queryCount l := by
        simp only [queryCount,List.map_append,List.count_append,zero,Nat.zero_add]
      rw [count]
      simpa only [Soundness.SetsRom.levelCap,MldsaGkr.levelCap,Nat.zero_add] using
        (finish_price P hP ok x cs).bound more empty last ((Spec.bindD_after split empty).mp hd)

theorem cert_charge {h} (hr : (Soundness.SetsRom.program P hP n x).Reachable h) (hb : Boundary h) :
    (cert P hP ok x).ε h ≤ rawError (atHistory (variant P hP) (depth n) h).numerator := by
  change Spec.certε (Soundness.SetsRom.closeRoot P hP (soundSpec P hP ok x)) h ≤ _
  delta Spec.certε
  split
  next yes =>
    change (soundSpec P hP ok x).V [] h ≤ _
    have hd : (soundSpec P hP ok x).D [] h := yes.2.2
    by_cases nil : h=[]
    · subst h
      exact ((soundSpec P hP ok x).start_V [] rfl).trans zero_le
    · rw [soundProgram P hP ok x] at hr
      have out := boundProgram P hP ok x (reach_nil_iff.mpr hr) nil ((endsMove_iff_boundary nil).mpr hb)
      delta soundSpec at hd ⊢
      rw [((pinSpec% MldsaGkr.Soundness.WholePrice MldsaGkr.congr_terms) _ _).1]
      rw [((pinSpec% MldsaGkr.Soundness.WholePrice MldsaGkr.congr_terms) _ _).2] at hd
      exact out hd
  next => exact zero_le

private theorem move_head {d Q G} {C : CertG Q G} {h q op tail}
    (fit : Fits (fun _ => True) (op::tail) q)
    (price : Boundary h → C.ε h ≤ rawError (atHistory v d h).numerator) :
    (groupCosts C h q).sum ≤ sumRows (currentRow (atHistory v d h) op tail) := by
  by_cases hb : Boundary h
  · obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (lastWork_iff.mpr hb)
    have hg' : (atHistory v d h).lastWork = some g := hg
    have cost (o : Verifier.Op) (b : o.boundary = none) :
        sumRows (currentRow (atHistory v d h) o tail) = rawError (atHistory v d h).numerator := by
      delta currentRow
      rw [hg',b]
      rfl
    cases fit <;> simp [groupCosts,hb] <;> exact (price hb).trans_eq (cost _ rfl).symm
  · cases fit <;> simp [groupCosts,hb]

theorem run_rows {d Q G} {C : CertG Q G}
    (price : ∀ {h}, Q.Reachable h → Boundary h → C.ε h ≤ rawError (atHistory v d h).numerator)
    {h q es} (run : RunCosts C h q es) {os} (hr : Q.Reachable h)
    (ha : Q.after h = some q) (fit : Fits (fun _ => True) os q) :
    es.sum ≤ sumRows (rowsFrom (Profiles.suffixSchedule v d) (atHistory v d h) os) := by
  induction run generalizing os with
  | halt h q =>
    cases os with
    | nil => cases fit <;> simp [groupCosts]
    | cons op tail =>
      rw [rowsFrom,(pinSpec% MldsaGkr.Soundness.Interactive MldsaGkr.sumRows_append)]
      exact (move_head v fit (price hr)).trans le_self_add
  | step nx rest ih =>
    obtain ⟨e,tail,rfl,rfl,hfit⟩ := (pinSpec% MldsaGkr.Soundness.Interactive MldsaGkr.next_tail) nx fit
    obtain ⟨reachable,after⟩ := next_valid nx hr ha
    have rem := ih reachable after hfit
    rw [cursor_snoc] at rem
    rw [List.sum_append,rowsFrom,(pinSpec% MldsaGkr.Soundness.Interactive MldsaGkr.sumRows_append)]
    exact add_le_add (move_head v fit (price hr)) rem

def total (d : Nat) := Profiles.rawSum (Profiles.ledger v d)

theorem census {d : Nat} (hd : Verifier.Sets.DepthOK v d) :
    ((Profiles.events v d).map Occurrence.numerator).sum = total v d ∧
    ((Profiles.events v d).map (fun r => Security128.charge r.work r.numerator)).sum =
      Profiles.roundedSum (Profiles.ledger v d) ∧
    ∀ r ∈ Profiles.ledger v d, r.margin :=
  ⟨Profiles.census_eq v hd.1 (Proof.Sets.depth_le hd) (fun _ t => t),
   Profiles.census_eq v hd.1 (Proof.Sets.depth_le hd) Security128.charge,
   fun _ mem => (Profiles.all_prices v hd.1 (Proof.Sets.depth_le hd) mem).1⟩

include ok in
theorem interactive_root {G} {C : CertG (Soundness.SetsRom.program P hP n x) G}
    (price : ∀ {h}, (Soundness.SetsRom.program P hP n x).Reachable h → Boundary h →
      C.ε h ≤ rawError (atHistory (variant P hP) (depth n) h).numerator)
    (hd : C.D []) (σ : Proof.Interactive.Strategy) :
    accBad σ G [] (Soundness.SetsRom.program P hP n x) ≤ rawError (total (variant P hP) (depth n)) := by
  rw [← (census _ ((count_depth _ _).mp ok).2).1]
  apply (Proof.Sets.Interactive.certG_interactive_le C σ .nil (by trivial) (by simp [after]) hd).trans
  apply iSup_le
  rintro ⟨_,run⟩
  have cost := run_rows _ price run .nil (by simp [after]) (Verifier.Sets.programFit (preflight_eq _ ok) x)
  delta Profiles.events Profiles.eventsFor
  simp only [max_self]
  rw [List.append_assoc]
  exact cost

/-- Loss on the actual scheduled verifier for either of the 44-form predicates. -/
def interactiveLoss (n : Nat) (d : Verifier.Digest) (σ : Proof.Interactive.Strategy) :=
  ∀ G ∈ [Soundness.SetsRom.TraceGood P hP n d, Soundness.SetsRom.GoodCand P hP n d],
    accBad σ G [] (Soundness.SetsRom.program P hP n d) ≤ rawError (total (variant P hP) (depth n))

include ok in
theorem interactive_sound (σ : Proof.Interactive.Strategy) : interactiveLoss P hP n x σ := by
  have start : (cert P hP ok x).D [] := (soundSpec P hP ok x).start_D [] rfl
  intro G mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact interactive_root P hP ok x (C:=cert P hP ok x) (cert_charge P hP ok x) start σ
  · exact interactive_root P hP ok x (C:=candidateCert P hP ok x) (cert_charge P hP ok x) start σ

end
end MldsaGkr.Proof.Protocol.Indexed
