import MldsaGkr.Soundness.Selection
import MldsaGkr.Proof.Protocol.Prefix
import MldsaGkr.Proof.Protocol.SelectionLayer

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound VerifierProgram

def rootEntry (p : Nat) (h : List Ev) : Prop :=
  40 + p ≤ 64 ∧ ∃ (rs : List E) (W : Word), h = rs.map Ev.read ++ [.commit (p+11) 64 W] ∧ WellShaped 64 W

def initial (n : Nat) (s : Schedule (depth n)) : VerifierProgram Unit := do
  require (validCount n)
  shapeFrag n (depth n)
  root s

theorem root_code {s : Schedule p} (hs : Checked p s) :
    root s = readCommitment (p+11) 64 (rootRowWords 6) := by
  obtain ⟨lv,t,hc,hk,hr⟩ := root_geometry hs
  rw [root,hc]
  simp only [levelHeight,hk,hr]
  rw [show 16+p-6+1 = p+11 by lia]
  rfl

noncomputable def initialSpec (n : Nat) (s : Schedule (depth n)) (hs : Checked (depth n) s) :
    Spec (initial n s) (fun h => h = []) (fun _ => rootEntry (depth n)) εmsg 0 0 := by
  let R := fun hist => 40 + depth n ≤ 64 ∧ ∃ rs : List E, hist = rs.map Ev.read
  have step (h x) (hr : R h) : R (h ++ [.read x]) := by
    obtain ⟨tag,rs,rfl⟩ := hr
    exact ⟨tag,rs++[x],by simp⟩
  unfold initial
  apply (Spec.require (Post := fun _ => R) (fun _ h guard => ⟨guard.2,[],h⟩)).bind'
  intro _
  unfold shapeFrag
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
  apply (readNSuccSpec R step zero_le 3).bind'
  intro xs
  apply (Spec.require (Post := fun _ => R) (fun _ h _ => h.2)).bind'
  intro _
  rw [root_code hs]
  apply Spec.commitP _ _ _ _ zero_le
  rintro _ W ⟨tag,rs,rfl⟩ hw
  exact ⟨tag,rs,W,rfl,hw⟩

private noncomputable def pool (s : Schedule p) (cs : List (Nat × Nat × Word)) :=
  Candidates (16+p) 1 ((codes s 0).thr 0) (wordOf cs 0)

noncomputable def initialOod (n : Nat) (hh : Hdr n (depth n)) (s : Schedule (depth n)) (hs : Checked (depth n) s)
    (d : Verifier.Digest) : MldsaGkr.Proof.Protocol.OodStep (subject n hh s) d (rootEntry (depth n)) := by
  let μ := 16+depth n
  have budget : s.ℓ₀.choose 2 * μ ≤ 2^18 := by
    obtain ⟨ls⟩ := s
    cases ls with
    | nil => contradiction
    | cons lv t =>
      rw [Nat.choose_two_right]
      exact (head_bounds hs).1
  let S := oodSpec (pool s) (fun _ => True) (L := s.ℓ₀) (by lia)
    (fun _ _ => (candidate_bound hs _).1) (fun _ _ => (candidate_bound hs _).2)
    (div_card_lt_one (budget.trans (by decide)))
    (εmax := discounted (s.ℓ₀.choose 2 * μ) 15) (T := 0) (by rw [add_zero]; exact le_rfl) zero_le
  let post := fun claim h => (subject n hh s).separated h ∧
    ((subject n hh s).good d h ∨ ¬ (subject n hh s).good d h) ∧
      ∃ z y, (subject n hh s).point h = some z ∧ (subject n hh s).answer h = some y ∧
        claim = oodClaim (List.ofFn z) y
  have localSpec (H : List Ev) : Spec (oodFrag (depth n)) (fun h => h=H ∧ rootEntry (depth n) H)
      post εmsg 0 0 := by
    by_cases entry : rootEntry (depth n) H
    · refine (MldsaGkr.Proof.Opening.atStart H S ?_).mono (fun _ h => ⟨h.1,trivial⟩)
        (fun _ _ h => h) (discount_le _ _ budget) le_rfl le_rfl
      intro l c _ ha good
      obtain ⟨z,y,hz,rfl,rfl⟩ := MldsaGkr.Proof.Opening.at_return ha
      obtain ⟨tag,rs,W,rfl,_⟩ := entry
      let hist := recorded rs (depth n+11) 64 W z y []
      have eq : (rs.map Ev.read ++ [.commit (depth n+11) 64 W]) ++
          (MldsaGkr.Proof.Opening.drawLog z ++ [.read y]) = hist := by simp [hist,recorded,MldsaGkr.Proof.Opening.drawLog]
      rw [eq] at good ⊢
      obtain ⟨z',y',claim,_,_,sep⟩ := good
      have weight := congrArg Prod.fst claim
      change eqEval z = eqEval z' at weight
      have bound : OodSep (rootList s hist) z := by
        intro a ha b hb hab
        simpa only [stackAt,weight] using sep a ha b hb hab
      have ans := rootAnswer_recorded rs (depth n+11) 64 W z y []
      rw [hz] at ans
      have list : List.ofFn (fun i : Fin μ => z.getD i 0) = z := Protocol.ofFn_getD hz
      refine ⟨⟨tag,rs,_,_,W,z,y,[],hz,rfl,?_⟩,Classical.em _,(fun i : Fin μ => z.getD i.val 0),y,?_,?_,?_⟩
      · simpa only [hist,rootList_recorded] using bound
      · change (rootAnswer _ hist).map _ = _
        rw [ans]; rfl
      · change (rootAnswer _ hist).map _ = _
        rw [ans]; rfl
      · exact congrArg (fun xs => oodClaim xs y) list.symm
    · exact Spec.dead.mono (fun _ h => entry h.2) (fun _ _ h => h) le_rfl zero_le le_rfl
  exact (Spec.exPre localSpec).mono (fun h hE => ⟨h,rfl,hE⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end MldsaGkr
