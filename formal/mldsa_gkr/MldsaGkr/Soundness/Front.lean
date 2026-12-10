import MldsaGkr.Soundness.Rings
import MldsaGkr.Soundness.Queries
import MldsaGkr.Proof.Protocol.Assemble

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

theorem front_split (n : Nat) (s : Schedule (depth n)) (d : Verifier.Digest) :
    front n s d = ((initial n s).bind fun _ => toRingA n (depth n) d).bind (actualRings (depth n)) := by
  unfold front reducedClaims initial toRingA frontData rowKeccak actualRings familyInputs families
  simp only [List.mapM_cons,List.mapM_nil,stage,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

theorem front_shape {n s d h v} (hs : Checked (depth n) s)
    (hr : (front n s d).Reachable h) (ha : (front n s d).after h = some (.ret v)) :
    ShapeOK₀ (16+depth n) 1 (commits h) := by
  obtain ⟨ops,hop,F⟩ := (front_fits n s hs d).history ha
  cases F
  have shape := shapesOf h
  have eq : h.map EvOp = prefixOps (depth n) := by simpa using hop
  have skip := reductions_all (depth n) (checked_depth_le hs) (fun op => (Op.commitShape op).isNone) rfl rfl (fun _ _ => rfl)
  have empty : (reduceOps (depth n)).filterMap Op.commitShape = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp skip x hx)
  rw [eq] at shape
  simp only [prefixOps,List.filterMap_append,empty,List.append_nil] at shape
  change [(depth n+11,64)] = _ at shape
  have len := congrArg List.length shape
  rw [List.length_map] at len
  obtain ⟨⟨ht,w,W⟩,hw⟩ := List.length_eq_one_iff.mp len.symm
  simp only [hw,List.map_singleton,List.cons.injEq,Prod.mk.injEq,and_true] at shape
  obtain ⟨rfl,rfl⟩ := shape
  refine ⟨len.symm, W, ?_, shaped hr (depth n+11,64,W) (by simp [hw])⟩
  rw [hw]
  change some (depth n+11,64,W) = some (16+depth n-6+1,64,W)
  rw [show 16+depth n-6+1 = depth n+11 by lia]

theorem saved_data {n hh s H o} (seen : Seen s H) (save : savedBy (subject n hh s) o H) :
    ∃ z y, z.length = 16+depth n ∧ rootAnswer (16+depth n) H = some (z,y) ∧
      OodSep (rootList s H) z ∧ o = oodClaim z y := by
  obtain ⟨z,y,hz,ans,sep⟩ := seen.data
  obtain ⟨pt,v,hp,hv,rfl⟩ := save
  change (rootAnswer _ H).map _ = some pt at hp
  change (rootAnswer _ H).map Prod.snd = some v at hv
  rw [ans] at hp hv
  cases Option.some.inj hp
  cases Option.some.inj hv
  exact ⟨z,y,hz,ans,sep,congrArg (fun xs => oodClaim xs y) (ofFn_getD hz)⟩

theorem ring_pre {n hh s d H ra rb sa sb} (seen : Seen s H)
    (failure : (subject n hh s).good d H ∨ finalDoom (subject n hh s) H ra rb sa sb) (h : List Ev) :
    RingPre (selectedSet s H) (fun q => badCandidate n s d H q ∧ slices (depth n+7) rb q = sb)
      (slices (depth n+10) ra) sa h := by
  rintro q pick ⟨⟨bad,hB⟩,hA⟩
  rcases failure with good | fail
  · obtain ⟨q',hq',hg⟩ := subject_good.mp good
    obtain rfl := Option.some.inj ((winner_is.mpr hq').symm.trans (winner_is.mpr pick))
    exact bad ⟨pick,hg⟩
  · apply fail q (by simpa [subject,seen.1] using winner_is.mpr pick) ⟨hA,hB,?_⟩
    obtain ⟨z,y,len,ans,_⟩ := seen.data
    obtain ⟨z',y',ans',hq⟩ := pick
    cases Option.some.inj (ans.symm.trans ans')
    refine ⟨fun i => z.getD i.val 0,y,?_,?_,?_⟩
    · change (rootAnswer _ H).map _ = _
      rw [ans]; rfl
    · change (rootAnswer _ H).map _ = _
      rw [ans]; rfl
    · exact (congrArg (stackAt q) (ofFn_getD len)).trans hq.2.1

private theorem ring_transition {α : Type} (S : Set α) (bad : α → Prop) (A : RingResult → α → Prop)
    (z : α → Fin 64 → E) (sb : Fin 64 → E) (a : RingResult) (h : List Ev)
    (pre : RingPost S (fun q => bad q ∧ z q = sb) A a h) :
    RingPre S (fun q => bad q ∧ A a q) z sb h := by
  rintro q hq ⟨⟨hb,ha⟩,he⟩
  exact pre q hq ⟨⟨hb,he⟩,ha⟩

noncomputable def ring_pair {n hh s d} (hs : Checked (depth n) s) (H : List Ev)
    (ra rb : List E) (sa sb : Fin 64 → E) (o : StackClaim)
    (lr : ra.length = 16+depth n) (kr : rb.length = depth n+13) :
    Spec (ringClaims (depth n) ra rb sa sb o)
      (fun _ => Seen s H ∧ ((subject n hh s).good d H ∨ finalDoom (subject n hh s) H ra rb sa sb))
      (fun cs h => ∃ a b, cs = stackClaims (depth n) a b o ∧
        RingPost (selectedSet s H) (fun q => badCandidate n s d H q ∧ StackClaim.Holds (16+depth n) (claimA a) q)
          (fun b q => StackClaim.Holds (16+depth n) (claimB (depth n) b) q) b h)
      εmsg 0 (eBatchOf 3 s.ℓ₀) := by
  let bad := badCandidate n s d H
  let S := selectedSet s H
  let A := fun a q => StackClaim.Holds (16+depth n) (claimA a) q
  let B := fun b q => StackClaim.Holds (16+depth n) (claimB (depth n) b) q
  let z := slices (μ := 16+depth n) (depth n+7) rb
  have cap := root_budget hs
  have feeA : discounted (2*s.ℓ₀) 13 ≤ εmsg := discount_le 13 _ (by lia)
  have feeB : discounted (4*s.ℓ₀) 13 ≤ εmsg := discount_le 13 _ (by lia)
  let L := ringA s hs H (fun q => bad q ∧ z q = sb) ra sa lr
  let R := fun a => ringB s hs H (fun q => bad q ∧ A a q) rb sb kr
  unfold ringClaims
  apply (L.mono (Post' := RingPost S (fun q => bad q ∧ z q = sb) A)
    (fun h pre => ring_pre (hh := hh) (d := d) pre.1 pre.2 h) (fun _ _ h => h) feeA le_rfl le_rfl).bind'
  intro a
  apply ((R a).mono (Post' := RingPost S (fun q => bad q ∧ A a q) B)
    (fun h pre => ring_transition S bad A z sb a h pre)
    (fun _ _ h => h) feeB le_rfl le_rfl).bind'
  intro b
  exact (Spec.ret _).mono (fun _ pre => ⟨a,b,rfl,pre⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

def claimsFalse {n : Nat} (s : Schedule (depth n)) (d : Verifier.Digest) (cs : List StackClaim) (h : List Ev) :=
  ∀ q ∈ rootList s h, badCandidate n s d h q → ∃ c ∈ cs, ¬ StackClaim.Holds (16+depth n) c q

theorem pair_post {n hh s d H o} (seen : Seen s H) (save : savedBy (subject n hh s) o H)
    (l : List Ev) (a b : RingResult)
    (post : RingPost (selectedSet s H) (fun q => badCandidate n s d H q ∧ StackClaim.Holds (16+depth n) (claimA a) q)
      (fun b q => StackClaim.Holds (16+depth n) (claimB (depth n) b) q) b (H++l)) :
    Seen s (H++l) ∧ claimsFalse s d (stackClaims (depth n) a b o) (H++l) := by
  obtain ⟨z,y,_,ans,sep,rfl⟩ := saved_data seen save
  obtain ⟨seen',_,root⟩ := seen.append l
  refine ⟨seen',?_⟩
  unfold claimsFalse
  rw [seen.bad_append l,root,stackClaims_eq]
  intro q hq bad
  by_cases pick : selected s H q
  · by_cases ha : StackClaim.Holds (16+depth n) (claimA a) q
    · exact ⟨_,by simp,fun hb => post q pick ⟨⟨bad,ha⟩,hb⟩⟩
    · exact ⟨_,by simp,ha⟩
  · exact ⟨_,by simp,not_holds_of_not_mem sep hq (fun hm => pick ⟨z,y,ans,hm⟩)⟩

noncomputable def joinSpec {n hh s} (hs : Checked (depth n) s) (d : Verifier.Digest) (v : SliceData) :
    Spec (actualRings (depth n) v) (sliceStateOf (subject n hh s) d v)
      (fun cs h => Seen s h ∧ claimsFalse s d cs h) εmsg 0 (eBatchOf 3 s.ℓ₀) := by
  rcases v with ⟨o,ra,sa,rb,sb⟩
  by_cases shape : ra.length=16+depth n ∧ sa.length=64 ∧ rb.length=depth n+13 ∧ sb.length=64
  · obtain ⟨lr,ls,kr,ks⟩ := shape
    have eq : actualRings (depth n) (o,ra,sa,rb,sb) =
        ringClaims (depth n) ra rb (sliceMsg sa) (sliceMsg sb) o := by
      have al : List.ofFn (sliceMsg sa) = sa := ofFn_getD ls
      have bl : List.ofFn (sliceMsg sb) = sb := ofFn_getD ks
      simp only [actualRings,ringClaims,al,bl]
    let pre := fun (H h : List Ev) => H <+: h ∧ savedBy (subject n hh s) o H ∧ Seen s H ∧
      ((subject n hh s).good d H ∨ finalDoom (subject n hh s) H ra rb (sliceMsg sa) (sliceMsg sb))
    have step (H : List Ev) : Spec (actualRings (depth n) (o,ra,sa,rb,sb)) (pre H)
        (fun cs h => Seen s h ∧ claimsFalse s d cs h) εmsg 0 (eBatchOf 3 s.ℓ₀) := by
      let track := fun h => H <+: h ∧ savedBy (subject n hh s) o H ∧ Seen s H
      let pair := (ring_pair (d := d) (hh := hh) hs H ra rb (sliceMsg sa) (sliceMsg sb) o lr kr).congr eq.symm
      apply (pair.frame track (fun _ _ t => ⟨t.1.trans (List.prefix_append ..),t.2⟩)).mono
        (fun _ h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2⟩) _ le_rfl le_rfl le_rfl
      rintro cs hist ⟨⟨⟨l,rfl⟩,save,seen⟩,a,b,rfl,post⟩
      exact pair_post seen save l a b post
    exact (Spec.exPre step).mono (fun _ h => h.2.2.2.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · apply Spec.dead.mono _ (fun _ _ h => h) le_rfl zero_le le_rfl
    rintro _ ⟨lr,ls,kr,ks,_⟩
    exact shape ⟨lr,ls,kr,ks⟩

def ready {n} (s : Schedule (depth n)) (d : Verifier.Digest) (cs : List StackClaim) (h : List Ev) :=
  (front n s d).after h = some (.ret cs) ∧ Seen s h ∧
    StackedPre (16+depth n) 1 ((codes s 0).thr 0) cs (badCandidate n s d h) (commits h)

noncomputable def frontSpec {n} (hh : Hdr n (depth n)) {s} (hs : Checked (depth n) s) (d : Verifier.Digest) :
    Spec (front n s d) (fun h => h=[]) (ready s d) εmsg 0 (eBatchOf 3 s.ℓ₀) := by
  have lo := depth_ge n
  have hi := checked_depth_le hs
  have split : (subject n hh s).depth = 4+(depth n-4) := by change depth n = _; lia
  let cov := coverageWith (subject n hh s) split (by lia) d (initialOod n hh s hs d)
  let spec := (((initialSpec n s hs).bind' fun _ => cov).bind' (joinSpec (hh := hh) hs d)).congr (front_split n s d).symm
  apply (MldsaGkr.Proof.Opening.atStart [] spec _).mono (fun _ hr => ⟨hr,hr⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro l cs hr ha post
  simp only [List.nil_append] at post ⊢
  exact ⟨ha,post.1,front_shape hs (reach_nil_iff.mp hr) ha,post.2⟩

end MldsaGkr
