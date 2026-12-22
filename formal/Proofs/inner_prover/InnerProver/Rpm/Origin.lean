import InnerProver.Assemble.All
import InnerProver.Coins.All

namespace MldsaGkr.Prover.RpmProof
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)
open Root MldsaGkr.Verifier

private theorem split_walk {α β : Type} {s : Script α} {k : α → Script β}
    {es : List Ev} {v : β} (hw : (s >>= k).walk es = some (.ret v)) :
    ∃ a xs ys, Fixed.draws es = Fixed.draws xs ++ Fixed.draws ys ∧
      s.walk xs = some (.ret a) ∧ (k a).walk ys = some (.ret v) := by
  induction es generalizing s with
  | nil =>
    cases s <;> simp only [Script.bind_eq, Script.bind, Script.walk, Option.some.injEq,
      reduceCtorEq] at hw
    exact ⟨_, [], [], rfl, rfl, congrArg some hw⟩
  | cons e es ih =>
    cases s with
    | ret a => exact ⟨a, [], _, rfl, rfl, hw⟩
    | _ =>
      generalize he : e = e' at hw ⊢
      cases e' <;> simp only [Script.bind_eq, Script.bind, Script.walk, Script.step,
        Option.bind_none, Option.bind_some, reduceCtorEq] at hw
      obtain ⟨a,xs,ys,hd,hs,hk⟩ := ih hw
      refine ⟨a, e :: xs, ys, ?_, ?_, hk⟩ <;> rw [he]
      · simp only [Fixed.draws, hd, List.cons_append]
      · exact hs

-- Before the first family there are no row queries. Thus even an arbitrary
-- completed script walk has the schedule's draw count, independent of replies.
private theorem count_walk {α β : Type} {s : Script α} {P : VerifierProgram β}
    {R : Commits → α → β → Prop} {cs : Commits} {ops : List Op} {Q : β → Prop}
    {es : List Ev} {a : α} (fit : Fits Q ops P) (hq : Op.query ∉ ops)
    (hf : Follows R s P cs) (hw : s.walk es = some (.ret a)) :
    (Fixed.draws es).length = ops.count .draw := by
  induction fit generalizing cs s es with
  | query => simp at hq
  | fail => cases s <;> contradiction
  | ret =>
    cases s <;> simp only [Follows] at hf
    cases es with
    | nil => rfl
    | cons e => cases e <;> contradiction
  | read _ ih | draw _ ih | work _ ih | commit _ ih =>
    cases s <;> simp only [Follows] at hf
    cases es with
    | nil => simp [Script.walk] at hw
    | cons e =>
      cases e <;> simp only [Script.walk, Script.step, Option.bind_none, Option.bind_some,
        reduceCtorEq] at hw
      have tail := fun h => hq (List.mem_cons_of_mem _ h)
      simp [Fixed.draws]
      first | exact ih _ tail hf hw | exact ih _ tail (hf _) hw
            | exact ih tail hf hw | exact ih tail hf.2 hw

private def front (p : Nat) :=
  reads 4 ++ [.commit (p+11) 64] ++ oodOps p ++ productPlan p ++ rowOps p

attribute [local irreducible] productFrag rowcheckFrag in
private theorem front_fit (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) :
    Fits (fun _ => True) (front (depth n)) (do
      let (c,β,leaves) ← rootProgram n
      let os ← rowcheckFrag (depth n) β leaves
      return (c,os)) := by
  let p := depth n
  have sh : Fits (fun _ => True) (reads 4) (shapeFrag n p) := by
    unfold shapeFrag
    exact (Fits.reads _).lastSeq fun _ _ => (Fits.check _).weakening (fun _ _ => trivial)
  unfold front
  refine Fits.seq (Q := fun _ => True) ?_ fun (_,β,leaves) _ =>
    (rowFit p β leaves).lastSeq fun _ _ => Fits.pure _ trivial
  unfold rootProgram
  dsimp only
  rw [root_geometry_eq n lo hi]
  simp only [List.append_assoc]
  exact (Fits.check _).seq fun _ _ => sh.seq fun _ _ => (commitFit _ _).seq fun _ _ =>
    (oodFit _).seq fun _ _ => (productFit _).lastSeq fun _ _ => Fits.pure _ trivial

private theorem no_query {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 24) :
    Op.query ∉ front p ∧ Op.query ∉ keccakOps p := by
  have h : Op.query ∉ reduceOps p := fun h =>
    Bool.false_ne_true (List.all_eq_true.mp (Coins.schedule_checks lo hi).1 _ h)
  simp only [reduceOps, List.mem_append, not_or] at h
  simp only [front, List.mem_append, not_or]
  have hr : Op.query ∉ reads 4 := by decide
  simp only [hr, List.mem_singleton, reduceCtorEq, not_false_eq_true, true_and]
  tauto

def offset (p : Nat) := (front p).count .draw + (keccakOps p).count .draw

def flag (p : Nat) (xs : List E) : Bool :=
  (Families.indices p (offset p)).any (fun j => xs[j]? == some 0)

private theorem ret_walk {α : Type} {x y : α} {es : List Ev}
    (h : (pure x : Script α).walk es = some (.ret y)) : x = y ∧ es = [] := by
  cases es with
  | nil => exact ⟨Option.some.inj h |> Script.ret.inj, rfl⟩
  | cons e => cases e <;> contradiction

private theorem locate (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) (g : Bridge.Records.Stack (2^p))
    (before after : List E) (es : List Ev) (vs : List Proof.Protocol.InputsMsg)
    (pts : List (List E)) (h : before.length = offset p)
    (hw : (familiesScript p lo g).walk es = some (.ret (vs,pts))) :
    pts.any zeroDenominator = flag p (before ++ Fixed.draws es ++ after) := by
  let xs := before ++ Fixed.draws es ++ after
  let raw := fun j : Nat => xs[j]?.getD 0
  have he : Fixed.AtOffset raw (offset p) es := by
    intro j x hj
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
    unfold raw xs
    rw [List.append_assoc, ← h, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left lt, hj]
    rfl
  obtain ⟨_,_,_,bounds,_,iff⟩ := families_origin p lo hi g raw _ es he vs pts hw
  apply Bool.eq_iff_iff.mpr
  rw [iff, flag, List.any_eq_true]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hj' : j < xs.length := by
    have := (bounds j hj).2
    simp only [xs,List.length_append]
    omega
  change raw j = 0 ↔ (xs[j]? == some 0) = true
  simp [raw, List.getElem?_eq_getElem hj']

attribute [local irreducible] Follows rootScript rowcheckScript lanesScript familiesScript
  lincheckScript ringsScript openingScatter
set_option maxRecDepth 8192

theorem body_origin (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24)
    (D : D32) (g : WordStack n) (hg : Good n D g) (es : List Ev) (v : Bool)
    (hw : (body n D (canonical n g)).walk es = some (.ret v)) :
    v = flag (depth n) (Fixed.draws es) := by
  have hp := (depth_le_iff n 24).mpr ⟨by decide,hi⟩
  obtain ⟨nf,nk⟩ := no_query (depth_ge n) hp
  unfold body at hw
  obtain ⟨points,main,rest,full,hm,hr⟩ := split_walk hw
  obtain ⟨rfl,rfl⟩ := ret_walk hr
  unfold monitored at hm
  obtain ⟨⟨z,os⟩,a,bc,ha,wa,wbc⟩ := split_walk hm
  obtain ⟨k,b,ct,hb,wb,wct⟩ := split_walk wbc
  obtain ⟨⟨vs,pts⟩,c,t,hc,wc,wt⟩ := split_walk wct
  obtain ⟨⟨r,s⟩,_,t',_,_,wt'⟩ := split_walk wt
  obtain ⟨_,_,_,_,_,last⟩ := split_walk wt'
  obtain ⟨rfl,_⟩ := ret_walk last
  have la := count_walk (front_fit n lo hi) nf (root_rows_complete n lo hi D g hg) wa
  have lb := count_walk (keccakFit _) nk (lanes_complete n D _ (canonical_good n D g hg) []) wb
  simp only [full,ha,hb,hc,Fixed.draws,List.append_nil,← List.append_assoc]
  exact locate _ (depth_ge n) hp _ (Fixed.draws a ++ Fixed.draws b) (Fixed.draws t) c vs pts
    (by rw [List.length_append,la,lb]; rfl) wc

end MldsaGkr.Prover.RpmProof
