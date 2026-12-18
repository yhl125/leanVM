import MldsaGkr.Soundness.FrontBill
import MldsaGkr.Soundness.OpeningPrices

namespace MldsaGkr

variable {α : Type}

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal

private theorem price_cases {ι : Type} {P : VerifierProgram α} {pre : ι → List Ev → Prop} {post ε L T}
    {F : ∀ j, Spec P (pre j) post ε L T} {cap i} (each : ∀ j, Priced cap i (F j)) :
    Priced cap i (Spec.exPre F) := by
  classical
  constructor
  intro h l hr ne hm hd
  unfold Spec.exPre at hd ⊢
  dsimp only at hd ⊢
  by_cases ok : ∃ j, pre j h
  · simp only [dite_eq_left ok] at hd ⊢
    exact (each _).bound hr ne hm hd
  · simp [ok] at hd

private theorem price_anchor {P : VerifierProgram α} {pr po ε L T} {S : Spec P pr po ε L T}
    {cap i base Q tr} (h : Priced cap i S) : Priced cap i (atStart (Q:=Q) base S tr) := by
  classical
  constructor
  intro start l hr ne hm hd
  change (if start=base then S.V start l else 1) ≤ _
  rw [ite_eq_left hd.2]
  exact h.bound hr ne hm hd.1

theorem finish_price {n s d} (hs : Checked (depth n) s) (cs : List StackClaim) :
    Priced (MldsaGkr.levelCap s) 0 (finishBool (d:=d) hs cs) := by
  unfold finishBool
  apply Priced.bind
  · unfold finish
    apply Priced.mono
    apply price_cases
    intro H
    split
    · apply Priced.mono
      apply price_anchor
      apply stacked_price
    · exact Priced.dead.mono
  · intro a l _
    exact Priced.noMove (NoMoves.ret _).noMove

def charge (s : Schedule p) (b index level work : Nat) : Nat :=
  if index ≤ (prefixOps p).length then (frontCosts p b).getD (index-1) 0 else levelCost s level work

theorem prefix_queries {s : Schedule p} (hs : Checked p s) : (prefixOps p).count .query = 0 := by
  have red := reductions_all p (checked_depth_le hs) (· != .query) rfl rfl (fun _ _ => rfl)
  have miss : Op.query ∉ reduceOps p := fun mem => by simpa using List.all_eq_true.mp red .query mem
  simp [prefixOps,reads,List.count_eq_zero.mpr miss]

private theorem no_prefix_query {n s d h cs} (hs : Checked (depth n) s)
    (ha : (front n s d).after h = some (.ret cs)) : queryCount h = 0 := by
  obtain ⟨_,ht,F⟩ := (front_fits n s hs d).history ha
  cases F
  unfold queryCount
  rw [show h.map EvOp = prefixOps (depth n) by simpa using ht]
  exact prefix_queries hs

private theorem boundProgram {n s d} (hh : Hdr n (depth n)) (hs : Checked (depth n) s) :
    let F := frontSpec hh hs d
    let K := finishBool (d:=d) hs
    ∀ {h}, ((front n s d).bind (fun cs => (openingG s cs).bind fun _ => ret true)).Reach [] h → h ≠ [] → EndsMove h → (F.bind K).D [] h →
      (F.bind K).V [] h ≤ rawError (charge s s.ℓ₀ h.length (queryCount h) (priceClass h)) := by
  dsimp only
  intro h hr ne hm hd
  change Spec.bindV (frontSpec hh hs d) (finishBool hs) [] h ≤ _
  rcases reach_bind_pos hr with ⟨no,run,q,ha,_,_⟩ | ⟨cs,H,l,split,rfl,run,ret,more,_⟩
  · rw [charge,ite_eq_left (Meter.length_fit (front_fits n s hs d) ha)]
    exact (Spec.bindV_none no).le.trans ((front_bill hs).bound run ne hm ((Spec.bindD_none no).mp hd))
  · have len := Meter.ret_length (front_fits n s hs d) ret
    by_cases empty : l=[]
    · subst l
      simp only [List.append_nil] at *
      rw [charge,ite_eq_left len.le]
      exact (Spec.bindV_le_at_ret run ret).trans ((front_bill hs).bound run ne hm (((Spec.bindD_some split).mp hd).1 rfl))
    · rw [Spec.bindV_after split empty]
      have nonzero : 0 < l.length := List.length_pos_iff.mpr empty
      rw [charge,ite_eq_right (by simp only [List.length_append]; lia),priceClass_append empty]
      have zero := no_prefix_query hs ret
      have count : queryCount (H++l) = queryCount l := by
        simp only [queryCount,List.map_append,List.count_append,show (H.map EvOp).count .query = 0 from zero,
          Nat.zero_add]
      rw [count]
      simpa only [MldsaGkr.levelCap,Nat.zero_add] using (finish_price hs cs).bound more empty ((endsMove_append empty).mp hm)
        ((Spec.bindD_after split empty).mp hd)

private theorem congr_terms {P Q : VerifierProgram α} (eq : P=Q) {pre post e L T} (S : Spec P pre post e L T) :
    (S.congr eq).V = S.V ∧ (S.congr eq).D = S.D := by subst Q; exact ⟨rfl,rfl⟩

theorem cert_charge {n s d} (hh : Hdr n (depth n)) (hs : Checked (depth n) s) {h}
    (hr : (program n s d).Reachable h) (hb : Boundary h) :
    (cert n s d).ε h ≤ rawError (charge s s.ℓ₀ h.length (queryCount h) (priceClass h)) := by
  refine (cert_le h).trans ?_
  unfold Spec.certε
  split
  next yes =>
    unfold closedSpec at *
    simp only [dite_eq_left (And.intro hh hs)] at *
    change (soundSpec hh hs d).V [] h ≤ _
    have hd : (soundSpec hh hs d).D [] h := yes.2.2
    by_cases nil : h=[]
    · subst h
      exact ((soundSpec hh hs d).start_V [] rfl).trans zero_le
    · have eq := soundProgram n s d
      have run := eq ▸ hr
      have out := boundProgram (d:=d) hh hs (reach_nil_iff.mpr run) nil ((endsMove_iff_boundary nil).mpr hb)
      unfold soundSpec at hd ⊢
      rw [(congr_terms _ _).1]
      rw [(congr_terms _ _).2] at hd
      exact out hd
  next => exact zero_le

end MldsaGkr
