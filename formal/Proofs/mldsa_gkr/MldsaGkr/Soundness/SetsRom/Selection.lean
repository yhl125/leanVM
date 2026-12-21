import MldsaGkr.Soundness.SetsRom.History
import MldsaGkr.Soundness.SetsRom.Nonce
import MldsaGkr.Verifier.Sets.Subject
import MldsaGkr.Proof.Opening.Sets.OutsideDomain
import MldsaGkr.Soundness.Selection

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (Candidate)
open MldsaGkr.Verifier (EvOp reachedAfter)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound

variable (p : Params) (hp : Wide p) {n : Nat}

noncomputable abbrev winner := Verifier.Sets.gStar (variant p hp)
noncomputable abbrev subject := Verifier.Sets.subject (variant p hp)

theorem winner_is {h q} : winner p hp n h = some q ↔ selected p hp n h q :=
  Verifier.Sets.gStar_mem

theorem subject_good (ok : Verifier.Sets.validCount (variant p hp) n) {x h} :
    (subject p hp n ok).good x h ↔ GoodCand p hp n x h := by
  have cap := ((Verifier.Sets.native_preflight _ _).mp ok).2.1
  constructor
  · rintro ⟨q,g,win,st,good⟩
    exact ⟨q,g,win,st,cap,good⟩
  · rintro ⟨q,g,win,st,_,good⟩
    exact ⟨q,g,win,st,good⟩

/-- The verifier reads four header words before the first commitment. -/
def Seen (n : Nat) (H : List Ev) : Prop :=
  17 + depth n ≤ 40 ∧ ∃ rs ht w W z y t, rs.length = 4 ∧ z.length = 17+depth n ∧
    H = recorded rs ht w W z y t ∧ OodSep (rootList p hp n H) z

theorem recorded_header (ok : Verifier.Sets.validCount (variant p hp) n) {x rs ht w W z y t}
    (run : (program p hp n x).Reachable (recorded rs ht w W z y t)) : rs.length = 4 := by
  obtain ⟨_,ha⟩ := reachedAfter run
  obtain ⟨tail,eq,_⟩ := (full_fits p hp ok x).history ha
  let first := fun os : List Verifier.Op => (os.takeWhile (· == .read)).length
  have count (ls : List E) (rest : List Verifier.Op) :
      first ((ls.map Ev.read).map EvOp ++ .commit ht w :: rest) = ls.length := by
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      exact congrArg Nat.succ ih
  delta recorded at eq
  rw [List.map_append,List.append_assoc,List.map_cons,List.cons_append] at eq
  exact (count rs _).symm.trans ((congrArg first eq).trans rfl)

theorem rootList_recorded (n : Nat) (rs ht w W z y t) :
    rootList p hp n (recorded rs ht w W z y t) =
      Candidates (17+depth n) 1 (Verifier.Sets.fixedCodes (variant p hp) n 0).A W := by
  delta rootList Verifier.Sets.L0 Verifier.rootWord recorded
  rw [commits_append, commits_map_read]
  rfl

theorem recorded_data {n : Nat} {rs z : List E} (hr : rs.length = 4) (hz : z.length = 17+depth n)
    (ht w W y t) :
    let H := recorded rs ht w W z y t
    (∃ f, Verifier.oodPoint (17+depth n) H = some f ∧ List.ofFn f = z) ∧
      Verifier.oodAnswer (17+depth n) H = some y := by
  let pre := rs.map Ev.read ++ [.commit ht w W]
  have len : pre.length = 5 := by simp [pre,hr]
  have he : recorded rs ht w W z y t = pre ++ z.map Ev.sample ++ (.read y :: t) := by
    delta recorded
    simp only [pre,List.append_assoc,List.cons_append,List.nil_append]
  dsimp only
  rw [he]
  exact (Proof.Opening.Sets.read_point_answer pre len z hz y t).2

theorem selected_recorded {rs z : List E} (hr : rs.length = 4) (hz : z.length = 17+depth n)
    (ht w W y t q) :
    selected p hp n (recorded rs ht w W z y t) q ↔
      q ∈ oodCands (rootList p hp n (recorded rs ht w W z y t)) z y := by
  obtain ⟨⟨f,hf,eq⟩,hy⟩ := recorded_data hr hz ht w W y t
  delta selected Verifier.Sets.oodLeft
  rw [hf,hy]
  dsimp only
  rw [eq]

variable {p hp} {H : List Ev}

theorem Seen.data (hs : Seen p hp n H) :
    ∃ z y, z.length = 17+depth n ∧ rootAnswer (17+depth n) H = some (z,y) ∧
      OodSep (rootList p hp n H) z := by
  obtain ⟨_,rs,ht,w,W,z,y,t,_,hz,rfl,sep⟩ := hs
  refine ⟨z,y,hz,?_,sep⟩
  rw [←hz,rootAnswer_recorded]

theorem Seen.separated (hs : Seen p hp n H) : Verifier.Sets.sep (variant p hp) n H := by
  obtain ⟨_,rs,ht,w,W,z,y,t,hr,hz,rfl,sep⟩ := hs
  obtain ⟨⟨f,hf,eq⟩,_⟩ := recorded_data hr hz ht w W y t
  exact ⟨f,hf,eq.symm ▸ sep⟩

theorem Seen.selected_iff (hs : Seen p hp n H) (q) :
    selected p hp n H q ↔ ∃ z y, rootAnswer (17+depth n) H = some (z,y) ∧
      q ∈ oodCands (rootList p hp n H) z y := by
  obtain ⟨_,rs,ht,w,W,z,y,t,hr,hz,rfl,_⟩ := hs
  have ans := rootAnswer_recorded rs ht w W z y t
  rw [hz] at ans
  rw [selected_recorded p hp hr hz]
  simp only [ans,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun pick => ⟨z,y,⟨rfl,rfl⟩,pick⟩,fun ⟨_,_,⟨rfl,rfl⟩,pick⟩ => pick⟩

theorem Seen.append (hs : Seen p hp n H) (l : List Ev) :
    Seen p hp n (H++l) ∧ rootAnswer (17+depth n) (H++l) = rootAnswer (17+depth n) H ∧
      rootList p hp n (H++l) = rootList p hp n H := by
  obtain ⟨cap,rs,ht,w,W,z,y,t,hr,hz,rfl,sep⟩ := hs
  rw [recorded_append]
  refine ⟨⟨cap,rs,ht,w,W,z,y,t++l,hr,hz,rfl,?_⟩,?_,?_⟩
  · rw [rootList_recorded] at sep ⊢
    exact sep
  · rw [←hz,rootAnswer_recorded,rootAnswer_recorded]
  · rw [rootList_recorded,rootList_recorded]

theorem Seen.selected_append (hs : Seen p hp n H) (l : List Ev) :
    selected p hp n (H++l) = selected p hp n H := by
  have eq := (hs.append l).2.2
  obtain ⟨_,rs,ht,w,W,z,y,t,hr,hz,rfl,_⟩ := hs
  rw [recorded_append] at eq ⊢
  funext q
  apply propext
  rw [selected_recorded p hp hr hz, selected_recorded p hp hr hz, eq]

theorem Seen.bad_append (hs : Seen p hp n H) (x : Verifier.Digest) (l : List Ev) :
    badCandidate p hp n x (H++l) = badCandidate p hp n x H := by
  funext q
  apply propext
  rw [badCandidate_iff, badCandidate_iff, hs.selected_append l]

end MldsaGkr.Soundness.SetsRom
