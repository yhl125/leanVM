import MldsaGkr.Soundness.Signatures
import MldsaGkr.Proof.Rom.Queries

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count Record)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

theorem fixed_table_codes {p} (lo : 4≤p) (hi : p≤12) : codes (generated p) = Whir.Params.codesOf (16+p) 1 := by
  funext i
  rw [codes,Whir.Params.codesOf,fixed_table_witnessCodes lo hi]

private theorem mapped_values {xs : List Ev} {op : Op} {n} (f : E → Ev)
    (inv : ∀ e, EvOp e = op → ∃ v, e=f v) (he : xs.map EvOp = List.replicate n op) :
    ∃ vs : List E, xs = vs.map f ∧ vs.length=n := by
  induction n generalizing xs with
  | zero => obtain rfl := List.map_eq_nil_iff.mp he; exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ] at he
    obtain ⟨e,es,rfl,hv,rest⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨v,rfl⟩ := inv e hv
    obtain ⟨vs,rfl,len⟩ := ih rest
    exact ⟨v::vs,rfl,by simp [len]⟩

private theorem prefix_record {h : List Ev} {p} (hist : h.map EvOp = programOps p) :
    ∃ rs ht w W z y t, rs.length=4 ∧ z.length=16+p ∧ h = recorded rs ht w W z y t := by
  obtain ⟨tail,htail⟩ : ∃ tail, h.map EvOp = reads 4 ++ rootOp p :: .work 15 ::
      (draws (16+p) ++ .read :: tail) := by
    rw [hist]
    refine ⟨productPlan p ++ rowOps p ++ keccakOps p ++ familyOps p .eightButterflies ++ familyOps p .fourButterflies ++
      familyOps p .oneButterfly ++ familyOps p .pw ++ linearOps p ++ ringOps ++ ringOps ++ openingOps p,?_⟩
    simp only [programOps,reduceOps,oodOps,Fits.workOps,LeanVM.Parameters.Whir.oodGrindingBits,
      OfNat.ofNat_ne_zero,ite_false,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨pre,rest,rfl,readhead,restop⟩ := List.map_eq_append_iff.mp htail
  obtain ⟨rs,rfl,hr⟩ := mapped_values Ev.read (fun e he => by cases e <;> simp_all [EvOp]) readhead
  obtain ⟨root,rest,rfl,rootop,moves⟩ := List.map_eq_cons_iff.mp restop
  obtain ⟨work,rest,rfl,workop,moves⟩ := List.map_eq_cons_iff.mp moves
  obtain ⟨zs,afterZ,rfl,coords,post⟩ := List.map_eq_append_iff.mp moves
  obtain ⟨response,t,rfl,rsp,_⟩ := List.map_eq_cons_iff.mp post
  obtain ⟨z,rfl,hz⟩ := mapped_values Ev.sample (fun e he => by cases e <;> simp_all [EvOp]) coords
  cases root <;> try contradiction
  cases work <;> try contradiction
  cases response <;> try contradiction
  simp only [EvOp,Op.work.injEq] at workop
  subst_vars
  exact ⟨rs,_,_,_,z,_,_,hr,hz,rfl⟩

theorem reference_selection {p} (lo : 4≤p) (hi : p≤12) {h : List Ev} (hist : h.map EvOp = programOps p)
    (q : Column (16+p)) : selected (generated p) h q ↔ gStar (16+p) h = some q := by
  have start := startOnRun lo hi ((show h.map EvOp <+: programOps p by rw [hist]))
  obtain ⟨rs,ht,w,W,z,y,t,hr,hz,rfl⟩ := prefix_record hist
  let pre := rs.map Ev.read ++ [.commit ht w W,.grind 15]
  let H := recorded rs ht w W z y t
  have len : pre.length=6 := by simp [pre,hr]
  have eq : H = (pre ++ z.map Ev.sample) ++ (.read y::t) := by simp [H,recorded,pre,List.append_assoc]
  change pointStart (16+p) H = 6 at start
  obtain ⟨pt,point,ls⟩ := MldsaGkr.Proof.Opening.read_coords (16+p) pre z (.read y::t) hz.symm
    (by rw [←eq,start,len])
  rw [←eq] at point
  have answer : oodAnswer (16+p) H = some y := by
    unfold oodAnswer
    rw [start,eq,List.getElem?_append_right (by simp [len,hz])]
    simp only [List.length_append,len,List.length_map,hz,Nat.sub_self,List.getElem?_cons_zero]
    rfl
  have ans := rootAnswer_recorded rs ht w W z y t
  rw [hz] at ans
  have pool : rootList (generated p) H = L0 (16+p) H := by
    unfold rootList L0
    obtain ⟨_,_,facts⟩ := Whir.Params.level0Facts (Whir.Params.shapeOK_of_admissible (MldsaGkr.Proof.Opening.inner_admissible lo hi))
    rw [fixed_table_codes lo hi,facts.hthr₀]
    rfl
  change selected (generated p) H q ↔ gStar (16+p) H = some q
  change rootAnswer (16+p) H = some (z,y) at ans
  rw [gStar_mem]
  simp [selected,ans,oodLeft,point,answer,ls,pool]

private theorem reference_bad (n : Count) (d : Verifier.Digest) {h} (hist : h.map EvOp = programOps n.depth) :
    badCandidate n.val (generated n.depth) d h = badQ (p := n.depth) n d h := by
  funext q
  apply propext
  have sel := reference_selection (depth_ge n.val) (fixed_table_depth n.bounded) hist q
  have st : stackOf n n.depth q = some (sized n.val (stackWords q)) := stackOf_generic n.val q
  have tag : 40 + depth n.val ≤ 64 := by have := fixed_table_depth n.bounded; lia
  rw [badCandidate,badQ,sel,st,good_on_tag tag]
  classical
  simp only [Option.some.injEq,forall_eq',not_and_or]

theorem fixed_table_checked (n : Count) : Checked n.depth (generated n.depth) :=
  (profile n.val n.positive (by have := fixed_table_depth n.bounded; change 40+depth n.val ≤ 64; lia)).property

noncomputable def referenceCert (n : Count) (d : Verifier.Digest) : CertG (innerProgram n.val n.depth d)
    (TraceGood n.val (generated n.depth) d) :=
  (fixed_table_program n.positive n.bounded d) ▸ cert n.val (generated n.depth) d

theorem cert_error_cast {P Q : VerifierProgram Bool} {G : List Ev → Prop}
    (e : P=Q) (C : CertG P G) (h) :
    (e ▸ C : CertG Q G).ε h = C.ε h := by subst Q; rfl

theorem fixed_table_discount (n : Count) (d : Verifier.Digest) (h : List Ev) :
    2⁻¹ ^ min (grindBits h) 64 * (referenceCert n d).ε h ≤ ε (generated n.depth) (generated n.depth).ℓ₀ := by
  rw [referenceCert,cert_error_cast]
  exact group_discount n.val n.positive (n : HeaderShape).header _ (fixed_table_checked n) d h

theorem reference_family (n : Count) : familyVerifier n.val (generated n.depth) = MldsaGkr.Proof.Rom.familyVerifier n.val n.depth := by
  funext z
  rw [MldsaGkr.Proof.Rom.familyVerifier,MldsaGkr.Proof.Rom.verifierFam_inner]
  unfold familyVerifier
  rw [fixed_table_program n.positive n.bounded]

-- Only a returning history needs the fixed-table interpretation of the trace and winner.
noncomputable def fixedGoalCert (n : Count) {G} (mem : G ∈ [innerGoodRun n n.depth, goodCand n])
    (d : Verifier.Digest) : CertG (program n.val (generated n.depth) d) (G d) :=
  { cert n.val (generated n.depth) d with
    final := by
      intro h reach ok doom
      have trace := (cert n.val (generated n.depth) d).final reach ok doom
      have accepted := ok
      rw [fixed_table_program n.positive n.bounded] at accepted
      obtain ⟨_,eq,F⟩ := (programFit n.val n.depth (depth_ge n.val) d).history accepted
      cases F
      have hist : h.map EvOp = programOps n.depth := by simpa using eq
      have hi := fixed_table_depth n.bounded
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · unfold TraceGood at trace
        rw [fixed_table_trace n.positive n.bounded, fixed_table_codes (depth_ge n.val) hi,
          reference_bad n d hist] at trace
        exact trace
      · obtain ⟨q,pick,good⟩ := goodCand_of_trace (fixed_table_checked n) ok trace
        exact ⟨q,_,(reference_selection (depth_ge n.val) hi hist q).mp pick,
          stackOf_generic n.val q,good.2⟩ }

noncomputable def deployedEvent (n p : Nat) (G : Verifier.Digest → List Ev → Prop)
    (z : (((Verifier.Digest × Proof) × Bool) × Log)) :=
  z.1.2 = true ∧ (Fail (MldsaGkr.Proof.Rom.innerSeeds n p) z.2 ∨
    MldsaGkr.Proof.Rom.replay n p z.1.1 z.2 ≠ some true ∨ ¬ G z.1.1.1 (MldsaGkr.Proof.Rom.history n p z.1.1 z.2))

noncomputable def referenceEvent (n : Count) (G : Verifier.Digest → List Ev → Prop) (z : (((Verifier.Digest × Proof) × Bool) × Log)) :=
  deployedEvent n.val n.depth G z

private theorem reference_event (n : Count) (G) :
    acceptAndBadAt n.val (generated n.depth) G = referenceEvent n G := by
  funext z
  unfold acceptAndBadAt replayHistory referenceEvent deployedEvent
  simp only [fixed_table_program n.positive n.bounded]

theorem fixed_table_rom_reference (n : Count) (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat)
    (hA : IsTotalQueryBound A QA) :
    let s := generated n.depth
    ∀ G ∈ [innerGoodRun n n.depth,goodCand n], PrFullLog A (MldsaGkr.Proof.Rom.familyVerifier n.val n.depth)
      (referenceEvent n G) ≤ let T := QA + QV s; T * (ε s s.ℓ₀ + 5*T / 2^256) := by
  dsimp only
  intro G mem
  rw [← reference_family, ← reference_event]
  have hs := fixed_table_checked n
  have hh := (n : HeaderShape).header
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] using
    rom_of_certificate n.val _ hs G (fixedGoalCert n mem) (fun _ => cert_start hh hs) _
      (group_discount n.val n.positive hh _ hs) A QA hA

end MldsaGkr
