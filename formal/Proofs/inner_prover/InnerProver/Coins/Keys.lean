import InnerProver.Coins.Cache
import InnerProver.Coins.Rom
import MldsaGkr.Soundness.Nonce
import MldsaGkr.Soundness.Rom
import MldsaGkr.WhirExt.Geometry

namespace MldsaGkr.Prover.Coins
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom OracleComp OracleSpec
open LeanVM.Prover (searchM findNonceM buildTreeWithHash Tree)

def isWork : Op → Bool
  | .work _ => true
  | _ => false

-- Every level has exactly one search, also in the terminal branch.
theorem whir_work (mu used : ℕ) (cfg : List Whir.Level) :
    (whirOps mu used cfg).countP isWork = cfg.length := by
  have work : (Fits.workOps Whir.queryGrindingBits).countP isWork = 1 := rfl
  have read (n) : (reads n).countP isWork = 0 := by simp [reads,List.countP_replicate,isWork]
  have draw (n) : (draws n).countP isWork = 0 := by simp [draws,List.countP_replicate,isWork]
  have sum (w n) : (rounds w n).countP isWork = 0 := by
    simp [rounds,List.countP_flatten,read,isWork]
  have fold (n) : (List.replicate n foldOps).flatten.countP isWork = 0 := sum 2 n
  induction cfg generalizing used with
  | nil => rfl
  | cons lv rest ih =>
    rw [whirOps.eq_def]
    cases rest <;> simp [work,read,draw,fold,sum,ih,isWork,Nat.add_comm]

theorem levels_eq {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) :
    (generated p).levels.length = 3 + p / 4 := by
  have h := WhirExt.levels_count lo hi
  rw [config,List.length_map] at h
  omega

theorem work_count {n : ℕ} (tag : validCount n) (d : Digest256) :
    ∃ ops, Fits (fun _ ↦ True) ops (Verifier.program n (generated (depth n)) d) ∧
      ops.countP isWork = 3 + depth n / 4 := by
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  rw [← program_eq_verifier]
  refine ⟨_, full_fits hs, ?_⟩
  have hi : depth n ≤ 24 := by have := tag.2; omega
  have ho := (schedule_checks (depth_ge n) hi).1
  have h : (reduceOps (depth n)).countP isWork = 0 := by
    apply List.countP_eq_zero.mpr
    intro o h
    have := List.all_eq_true.mp ho o h
    cases o <;> simp_all only [ordinary,isWork,reduceCtorEq, not_false_eq_true]
  simp only [prefixOps,List.countP_append,h]
  change 0 + 0 + 0 + 0 + _ = _
  simp only [whir_work,config,List.length_map,zero_add]
  exact levels_eq (depth_ge n) hi

def Keeps (f : ℕ) (K : Finset PowKey) (F G : KeccakState → Option KeccakState) :=
  ∀ t, (∀ k, keyOf f t = some k → k ∈ K) → G t = F t

variable {f : ℕ} {K : Finset PowKey} {F G : KeccakState → Option KeccakState}

theorem Keeps.flush (h : Keeps f K F G) {sp : Sponge} (hs : ProverSp sp) :
    G (duplexInput sp) = F (duplexInput sp) :=
  h _ (by simp [flush_not_nonce hs])

theorem Keeps.abs (h : Keeps f K F G) {sp : Sponge} (hs : ProverSp sp) (x : E) (tag : ℕ) :
    Compile.absorb G sp x tag = Compile.absorb F sp x tag := by
  unfold Compile.absorb duplex
  rw [h.flush hs]

theorem Keeps.draw (h : Keeps f K F G) {sp : Sponge} (hs : ProverSp sp) :
    squeeze G sp = squeeze F sp := by
  unfold squeeze duplex
  rw [h.flush hs]

def position (F : KeccakState → Option KeccakState) (sp : Sponge) : PowKey :=
  if sp.pending.length = 4 then (capOf ((F (duplexInput sp)).getD default), [])
  else (capOf sp.state, sp.pending)

-- Even the winner's second absorption names only this position.
theorem Keeps.trial (h : Keeps f K F G) {sp : Sponge} (hs : ProverSp sp)
    (hk : position F sp ∈ K) (x : E) : absorbNonce G sp x = absorbNonce F sp x := by
  unfold absorbNonce
  rw [h.abs hs]
  cases ha : Compile.absorb F sp x dsPowNonce with
  | none => rfl
  | some s =>
    have data : (capOf s.state, s.pending) =
        ((position F sp).1, (position F sp).2 ++ [(x,dsPowNonce)]) ∧ ValidPending s.pending := by
      rw [absorb_option] at ha
      unfold position
      split at ha
      · obtain ⟨v,hv,rfl⟩ := ha
        simp_all only [ite_true, Option.getD_some, List.nil_append]
        exact ⟨trivial,by simp,by simp [dsPowNonce]⟩
      · rename_i h4
        subst s
        rw [ite_eq_right h4]
        refine ⟨rfl,by simp; have := hs.1; omega,fun e he ↦ ?_⟩
        rcases List.mem_append.mp he with he | he
        · exact Or.inl (hs.2 _ he)
        · obtain rfl := List.mem_singleton.mp he
          exact Or.inr rfl
    have eq := h (duplexInput s) (by
      intro k he
      obtain ⟨n,hok,_,ht⟩ := keyOf_spec he
      rw [duplexInput_eq,nonceInput] at ht
      have hp := congrArg parsePending ht
      rw [parsePending_duplexOf _ data.2,parsePending_duplexOf _ (validPending_key hok n)] at hp
      have hc := congrArg capOf ht
      rw [capOf_duplexOf,capOf_duplexOf] at hc
      obtain ⟨h1,h2⟩ := Prod.mk.inj data.1
      have heq : position F sp = k := Prod.ext (h1.symm.trans hc)
        (List.append_inj' (h2.symm.trans hp) rfl).1
      exact heq ▸ hk)
    simp only [bind, Option.bind,duplex,eq]

theorem Keeps.scan (h : Keeps f K F G) {sp : Sponge} (hs : ProverSp sp)
    (hk : position F sp ∈ K) (bits : ℕ) : findNonceM G bits sp f = findNonceM F bits sp f := by
  suffices ∀ n c, searchM G bits sp n c = searchM F bits sp n c from this 0 f
  intro n c
  induction c generalizing n with
  | zero => rfl
  | succ c ih => simp only [searchM,h.trial hs hk,ih]

-- Replaying a completed path needs at most one key for each scheduled search.
theorem footprint {α : Type} {ops : List Op} {P : VerifierProgram α}
    (ok : Fits (fun _ ↦ True) ops P) (S : Strategy) (f : ℕ)
    (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (sp : Sponge) (hs : ProverSp sp) (h : List Ev) (cs : List (Tree × ℕ))
    {r : Option Bytes} (hr : proveFromM H F S f P sp h cs = some r) :
    ∃ K : Finset PowKey, K.card ≤ ops.countP isWork ∧ ∀ G, Keeps f K F G →
      proveFromM H G S f P sp h cs = some r := by
  classical
  induction ok generalizing sp h cs r with
  | ret | fail => exact ⟨∅, by simp, fun _ _ ↦ hr⟩
  | read _ ih =>
    change (Compile.absorb F sp _ _).bind _ = _ at hr
    obtain ⟨sp',e,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨t,ht,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨K,hc,hk⟩ := ih (S.msg h) sp' (proverSp_absorb hs e) _ _ ht
    refine ⟨K, by simpa [List.countP_cons,isWork] using hc, fun G hg ↦ ?_⟩
    simp only [proveFromM,hg.abs hs,e,bind,Option.bind,hk G hg]
    exact hr
  | draw _ ih =>
    change (squeeze F sp).bind _ = _ at hr
    obtain ⟨t,e,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨K,hc,hk⟩ := ih t.1 t.2 (proverSp_squeeze hs e) _ _ hr
    refine ⟨K, by simpa [List.countP_cons,isWork] using hc, fun G hg ↦ ?_⟩
    simp only [proveFromM,hg.draw hs,e]
    exact hk G hg
  | @work s k b _ ih =>
    change (findNonceM F b sp f).bind _ = _ at hr
    obtain ⟨o,e,hr⟩ := Option.bind_eq_some_iff.mp hr
    cases o with
    | none =>
      refine ⟨{position F sp}, by simp [List.countP_cons,isWork], fun G hg ↦ ?_⟩
      simp only [proveFromM,hg.scan hs (by simp) b,e]
      exact hr
    | some x =>
      change (absorbNonce F sp x).bind _ = _ at hr
      obtain ⟨s',ha,hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨t,ht,hr⟩ := Option.bind_eq_some_iff.mp hr
      have hp : ProverSp s'.2 := by
        obtain ⟨_, -, _, -, rfl⟩ := (absorbNonce_option _ _ _ _).mp ha
        exact ⟨by simp,by simp⟩
      obtain ⟨K,hc,hk⟩ := ih _ hp _ _ ht
      refine ⟨insert (position F sp) K, ?_, fun G hg ↦ ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by simp [List.countP_cons,isWork,hc])
      have hg' : Keeps f K F G := fun u hu ↦ hg u fun a h ↦ Finset.mem_insert_of_mem (hu a h)
      simp only [proveFromM,hg.scan hs (by simp) b,e,bind,Option.bind,
        hg.trial hs (by simp),ha,hk G hg']
      exact hr
  | @commit s k ht w row _ ih =>
    change (buildTreeWithHash H ht (S.word h)).bind _ = _ at hr
    obtain ⟨tree,et,hr⟩ := Option.bind_eq_some_iff.mp hr
    change (Compile.absorb F sp _ _).bind _ = _ at hr
    obtain ⟨sp0,e0,hr⟩ := Option.bind_eq_some_iff.mp hr
    change (Compile.absorb F sp0 _ _).bind _ = _ at hr
    obtain ⟨sp1,e1,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨t,ht,hr⟩ := Option.bind_eq_some_iff.mp hr
    have h0 := proverSp_absorb hs e0
    obtain ⟨K,hc,hk⟩ := ih _ (proverSp_absorb h0 e1) _ _ ht
    refine ⟨K, by simpa [List.countP_cons,isWork] using hc, fun G hg ↦ ?_⟩
    simp only [proveFromM,et,bind,Option.bind,hg.abs hs,e0,hg.abs h0,e1,hk G hg]
    exact hr
  | @query s k i ps _ ih =>
    simp only [proveFromM] at hr ⊢
    split at hr
    · exact ⟨∅, by simp, fun _ _ ↦ hr⟩
    · rename_i tree row _
      obtain ⟨t,ht,hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨K,hc,hk⟩ := ih _ _ hs _ _ ht
      refine ⟨K, by simpa [List.countP_cons,isWork] using hc, fun G hg ↦ ?_⟩
      simp only [hk G hg]
      exact hr

def allowed (f : ℕ) (K : Finset PowKey) : Bytes ⊕ KeccakState → Prop
  | .inl _ => True
  | .inr t => ∀ k, keyOf f t = some k → k ∈ K

open Classical in
noncomputable def limited (f : ℕ) (K : Finset PowKey) (l : Log) : QueryImpl KeccakCalls Option :=
  fun t ↦ if allowed f K t then logLookup l t else none

-- A deterministic replay with other keys unavailable covers the entire realized log.
theorem keys_subset {α : Type} (oa : OracleComp KeccakCalls α) :
    ∀ (l : Log) (z : α × Log), z ∈ support ((simulateQ loggedRO oa).run l) →
    keys f l ⊆ K → simulateQ (limited f K z.2) oa = some z.1 → keys f z.2 ⊆ K := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro l z hz h _
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind t mx ih =>
    intro l z hz h hr
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [OracleQuery.input_query, monadLift_self] at hz
    change z ∈ support ((loggedRO t).run l >>= fun p ↦ (simulateQ loggedRO (mx p.1)).run p.2) at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨p,hp,hz⟩ := hz
    have hp' : (p.2 = l ∨ p.2 = logRecord l t p.1) ∧ logLookup p.2 t = some p.1 := by
      rw [loggedRO_isLazySampler t l] at hp
      beta_reduce at hp
      cases hl : logLookup l t with
      | none =>
        rw [hl] at hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨u, -, rfl⟩ := hp
        exact ⟨Or.inr rfl, logLookup_logRecord_self hl u⟩
      | some u =>
        rw [hl] at hp
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨Or.inl rfl, hl⟩
    rw [simulateQ_query_bind] at hr
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id] at hr
    change (limited f K z.2 t).bind (fun u ↦ simulateQ _ (mx u)) = _ at hr
    unfold limited at hr
    split at hr
    · rename_i ha
      rw [logLookup_of_prefix (simulateQ_look_of_mem_support _ _ _ hz).1 hp'.2] at hr
      apply ih p.1 p.2 z hz _ hr
      rcases hp'.1 with e | e
      · rwa [e]
      rw [e]
      cases t with
      | inl x => simpa [logRecord,keys,fIns_append_inl] using h
      | inr t =>
        intro k hk
        simp only [logRecord,keys,fIns_append_inr,List.mem_toFinset,List.mem_filterMap] at hk
        obtain ⟨v,hv,he⟩ := hk
        rcases List.mem_append.mp hv with hv | hv
        · exact h (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hv,he⟩))
        obtain rfl := List.mem_singleton.mp hv
        exact ha k he
    · cases hr

end MldsaGkr.Prover.Coins
