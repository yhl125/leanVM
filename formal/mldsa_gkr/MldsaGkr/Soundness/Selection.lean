import MldsaGkr.Soundness.History
import MldsaGkr.Verifier.Subject

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound

private theorem selected_unique {s : Schedule p} {h a b} (ha : selected s h a) (hb : selected s h b) :
    a = b := by
  obtain ⟨z,y,he,ha⟩ := ha
  obtain ⟨z',y',he',hb⟩ := hb
  cases Option.some.inj (he.symm.trans he')
  exact hb.2.2 _ ha.1 ha.2.1

open Classical in
noncomputable def winner (s : Schedule p) (h : List Ev) : Option (Column (16+p)) :=
  if has : ∃ q, selected s h q then some has.choose else none


theorem winner_is {s : Schedule p} {h q} : winner s h = some q ↔ selected s h q := by
  classical
  unfold winner
  split
  next has =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ has.choose_spec,selected_unique has.choose_spec⟩
  next absent =>
    simp only [reduceCtorEq,false_iff]
    exact fun selected => absent ⟨q,selected⟩

def rootPoint (mu : Nat) (h : List Ev) : Option (Fin mu → E) :=
  (rootAnswer mu h).map fun res i => res.1.getD i.val 0

def rootValue (mu : Nat) (h : List Ev) := (rootAnswer mu h).map Prod.snd

/-- Once the first commitment and out-of-domain response are present, any continuation decodes the same answer. -/
def recorded (reads : List E) (height width : Nat) (W : Word) (z : List E) (y : E)
    (tail : List Ev) : List Ev :=
  reads.map Ev.read ++ .commit height width W :: .grind 15 :: (z.map Ev.sample ++ .read y :: tail)

def Seen (s : Schedule p) (hist : List Ev) : Prop :=
  40 + p ≤ 64 ∧ ∃ rs ht width W z y tail, z.length = 16+p ∧ hist = recorded rs ht width W z y tail ∧
    OodSep (Candidates (16+p) 1 ((codes s 0).thr 0) W) z

noncomputable def subject (n : Nat) (hh : Hdr n (depth n)) (s : Schedule (depth n)) : Subject :=
  ⟨⟨⟨n⟩,hh⟩,(if 40 + depth n ≤ 64 then winner s else fun _ => none),Seen s,
    rootPoint (16+depth n),rootValue (16+depth n)⟩

theorem stackOf_generic (n : Nat) (q : Column (16+depth n)) : Verifier.stackOf (shape n) (depth n) q =
    some (sized n (stackWords q)) := by
  unfold Verifier.stackOf
  rw [dite_eq_left rfl]
  apply congrArg some
  funext i
  change (q.values.get _).toBitVec = (q.values.get _).toBitVec
  apply congrArg (fun j => (q.values.get j).toBitVec)
  apply Fin.ext
  simp only [Fin.val_cast]

set_option maxRecDepth 8192 in
theorem subject_good {n hh s d h} : (subject n hh s).good d h ↔ GoodCand n s d h := by
  constructor
  · rintro ⟨q,g,win,hs,hg⟩
    change Verifier.stackOf (shape n) (depth n) q = some g at hs
    have eq := Option.some.inj ((stackOf_generic n q).symm.trans hs)
    by_cases tag : 40 + depth n ≤ 64
    · rw [show (subject n hh s).winner = winner s by simp [subject,tag]] at win
      exact ⟨q,winner_is.mp win,tag,(congrArg (Bridge.InnerRelation.PhysicalGood (shape n) (innerBytes d)) eq).mpr hg⟩
    · simp [subject,tag] at win
  · rintro ⟨q,pick,hg⟩
    exact ⟨q,_,by simpa [subject,hg.1] using winner_is.mpr pick,stackOf_generic n q,hg.2⟩

theorem rootAnswer_recorded (reads : List E) (height width : Nat) (W : Word) (z : List E) (y : E)
    (tail : List Ev) : rootAnswer z.length (recorded reads height width W z y tail) = some (z,y) := by
  let f := fun e : Ev => match e with | .sample x => some x | _ => none
  have coords : (z.map Ev.sample).mapM f = some z := by
    induction z with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,List.mapM_cons,ih]; rfl
  unfold recorded rootAnswer
  have front (ls : List E) (rest : List Ev) :
      ((ls.map Ev.read) ++ .commit height width W :: rest).dropWhile
        beforeRoot = .commit height width W :: rest := by
    induction ls with
    | nil => rfl
    | cons a as ih => exact ih
  rw [front]
  have len : (z.map Ev.sample).length = z.length := List.length_map _
  simp only
  rw [← len,List.take_left,List.getElem?_append_right (by lia)]
  simp only [Nat.sub_self,List.getElem?_cons_zero]
  change (do let xs ← (z.map Ev.sample).mapM f; return (xs,y)) = _
  rw [coords]
  rfl

theorem rootList_recorded (s : Schedule p) (reads : List E) (height width : Nat) (W : Word)
    (z : List E) (y : E) (tail : List Ev) :
    rootList s (recorded reads height width W z y tail) = Candidates (16+p) 1 ((codes s 0).thr 0) W := by
  simp [rootList,recorded,commits_append,commits_map_read,commits,wordOf]

theorem recorded_append (rs ht width W z y t l) :
    recorded rs ht width W z y t ++ l = recorded rs ht width W z y (t++l) := by
  simp [recorded,List.append_assoc]

theorem Seen.append {s : Schedule p} {H : List Ev} (hs : Seen s H) (l : List Ev) :
    Seen s (H++l) ∧ rootAnswer (16+p) (H++l) = rootAnswer (16+p) H ∧ rootList s (H++l) = rootList s H := by
  obtain ⟨tag,rs,ht,w,W,z,y,t,hz,rfl,sep⟩ := hs
  rw [recorded_append]
  refine ⟨⟨tag,rs,ht,w,W,z,y,t++l,hz,rfl,sep⟩,?_,?_⟩
  · rw [←hz,rootAnswer_recorded,rootAnswer_recorded]
  · rw [rootList_recorded,rootList_recorded]

theorem Seen.data {s : Schedule p} {H : List Ev} (hs : Seen s H) :
    ∃ z y, z.length = 16+p ∧ rootAnswer (16+p) H = some (z,y) ∧ OodSep (rootList s H) z := by
  obtain ⟨tag,rs,ht,w,W,z,y,t,hz,rfl,sep⟩ := hs
  refine ⟨z,y,hz,?_,?_⟩
  · rw [←hz,rootAnswer_recorded]
  · rwa [rootList_recorded]

theorem Seen.selected_append {s : Schedule p} {H} (hs : Seen s H) (l : List Ev) :
    selected s (H++l) = selected s H := by
  obtain ⟨_,ha,hr⟩ := hs.append l
  funext q
  simp only [selected,ha,hr]

theorem Seen.bad_append {n d} {s : Schedule (depth n)} {H} (hs : Seen s H) (l : List Ev) :
    badCandidate n s d (H++l) = badCandidate n s d H := by
  funext q
  unfold badCandidate
  rw [hs.selected_append l]

end MldsaGkr
