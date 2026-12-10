import MldsaGkr.Proof.Protocol.LinearKeccak
import MldsaGkr.Proof.Protocol.StageGeometry
import MldsaGkr.Proof.Protocol.FrontData
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
noncomputable section
local instance : DecidableEq TerminalDraw.Family := Classical.decEq _
def bfFamily (f : Fin 3) : TerminalDraw.Family := if f.val=0 then .eightButterflies else if f.val=1 then .fourButterflies else .oneButterfly
def noInput : InputsMsg := (⟨0,[],[],[]⟩,[])
def noOpening : RowOpening := ⟨0,[],[],0⟩
def inputRowAt (p : Nat) (f : TerminalDraw.Family) (c : InputsMsg) (s : Nat) :=
  familyRowAt p f c.1 (c.2.getD s 0) s

def publicRows (n p : Nat) (d : Verifier.Digest) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) : Claims (SparseRow E p) p where
  head := headRow n p
  digest := digestRow p d
  scalar term := match term with
    | .outLane l => laneRow n p k l
    | .middle => middleRow p k.mid.point k.mid.value
    | .opening j => openingRow (os.getD j.val noOpening)
    | .stage f s => inputRowAt p (bfFamily f) (vs.getD f.val noInput) s.val
    | .pwClaim => inputRowAt p .pw (vs.getD 3 noInput) 0
    | .wiring _ => 0

private theorem input_disagrees {p h} (he : p=4+h) (g : Records.Stack (2^p)) (f : TerminalDraw.Family)
    (v : InputsMsg) (bad : inputWrong f (he ▸ g) v.1 v.2) :
    if f = .pw then rowValue g (inputRowAt p f v 0) ≠ 0
    else ∃ s : Fin 8, rowValue g (inputRowAt p f v s.val) ≠ 0 := by
  subst p
  obtain ⟨c,eq,check,wrong⟩ := bad
  rcases v with ⟨out,targets⟩
  dsimp only at eq check ⊢
  subst out
  by_cases pw : f=.pw
  · subst f
    rw [ite_eq_left rfl,inputRowAt,pw_row_truth]
    exact (not_congr add_eq_zero_iff_E).mpr (pw_target_false c (inputs g .pw) targets check wrong)
  · rw [ite_eq_right pw]
    have b : stage f ≠ .pw := by cases f <;> simp_all [stage]
    obtain ⟨s,hs⟩ := bf_target_false b c (inputs g f) targets check wrong
    refine ⟨s,?_⟩
    rw [inputRowAt,bf_row_truth _ _ pw]
    exact (not_congr add_eq_zero_iff_E).mpr hs

private theorem target_indices {vs : List InputsMsg} (len : vs.length=4) {f v} (mem : (f,v) ∈ families.zip vs) :
    (f = .pw ∧ vs.getD 3 noInput = v) ∨
    ∃ j : Fin 3, bfFamily j = f ∧ vs.getD j.val noInput = v := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have hi' : i<4 := by simp [families,len] at hi; exact hi
  have fit : i < vs.length := len ▸ hi'
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  rw [List.getElem_zip] at left right
  have ev : vs.getD i noInput = v := (List.getD_eq_getElem _ _ fit).trans right
  interval_cases i
  · exact Or.inr ⟨0,left,ev⟩
  · exact Or.inr ⟨1,left,ev⟩
  · exact Or.inr ⟨2,left,ev⟩
  · exact Or.inl ⟨left.symm,ev⟩

theorem linear_entry (n : Verifier.Subject) {h} (he : n.depth = 4+h) (d : Verifier.Digest) (q : Keccak.Candidate n)
    (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg)
    (ho : openingShape n.depth os) (hk : keccakShape n.depth k) (hl : vs.length=4)
    (bad : afterFamilies n he d q os k vs) :
    let g := selectedStack n q
    let rows := publicRows n.val n.depth d os k vs
    ¬slicesTrue (Keccak.height n) (Keccak.qk n (Keccak.stack n q)) k.point k.slices ∨
      ∃ t, FalseTerm g (targets rows) (truths g rows) t := by
  let g := selectedStack n q
  let rows := publicRows n.val n.depth d os k vs
  have outs (t : ThetaTerm) (hw : rowValue g (rows.scalar t) ≠ 0) (notWire : ∀ s, t ≠ .wiring s) :
      FalseTerm g (targets rows) (truths g rows) t := by
    have ne := (rhs_disagrees ..).mpr hw
    cases t <;> first | exact ne | exact False.elim (notWire _ rfl)
  rcases bad with (wiring|opens|keccak)|⟨⟨f,v⟩,mem,wrong⟩
  · exact Or.inr (wire_failure n q d rows rfl rfl wiring)
  · obtain ⟨o,hit,wrong⟩ := opens
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hit
    let t : Fin 615 := ⟨j,ho.1 ▸ hj⟩
    refine Or.inr ⟨.opening t,outs _ ?_ (fun _ => by simp)⟩
    change rowValue g (openingRow (os.getD j noOpening)) ≠ 0
    rw [List.getD_eq_getElem _ _ hj,eq,opening_row_value,ne_eq,add_eq_zero_iff_E]
    exact wrong
  · by_cases sl : slicesTrue (Keccak.height n) (Keccak.qk n (Keccak.stack n q)) k.point k.slices
    · right
      obtain ⟨⟨hi,_,tag,slot,hlen,eq⟩,_⟩ := hk
      have hmid : k.mid.point.length = Keccak.height n+6 := by simp [eq,hi,hlen,Keccak.height]
      by_cases mid : colTrue (Keccak.height n) (Keccak.qk n (Keccak.stack n q)) k.mid
      · have wire : ¬Keccak.wireTrue n (Keccak.stack n q) k.inst k.out := fun pass => keccak ⟨mid,sl,pass⟩
        unfold Keccak.wireTrue at wire
        push Not at wire
        obtain ⟨l,lt,w⟩ := wire
        let lane : Fin 25 := ⟨l,lt⟩
        refine ⟨.outLane lane,outs _ ?_ (fun _ => by simp)⟩
        change rowValue (selectedStack n q) (laneRow n.val n.depth k lane) ≠ 0
        rw [lane_row_value,ne_eq,add_eq_zero_iff_E,Keccak.laneValue_eq _ _ hi]
        exact w
      · refine ⟨.middle,outs _ ?_ (fun _ => by simp)⟩
        change rowValue (selectedStack n q) (middleRow n.depth k.mid.point k.mid.value) ≠ 0
        rw [middle_row_value _ _ _ _ hmid,ne_eq,add_eq_zero_iff_E,Keccak.middleValue_eq _ _ hmid]
        exact fun h => mid ⟨tag,hmid,h⟩
    · exact Or.inl sl
  · right
    have hw := input_disagrees he g f v wrong
    rcases target_indices hl mem with ⟨rfl,eq⟩|⟨j,rfl,eq⟩
    · refine ⟨.pwClaim,outs _ ?_ (fun _ => by simp)⟩
      change rowValue g (inputRowAt n.depth .pw (vs.getD 3 noInput) 0) ≠ _
      simpa only [eq,ite_true] using hw
    · have ne : bfFamily j ≠ .pw := by unfold bfFamily; split_ifs <;> intro e <;> cases e
      obtain ⟨s,hs⟩ := (by simpa only [ite_eq_right ne] using hw : ∃ s : Fin 8, _)
      refine ⟨.stage j s,outs _ ?_ (fun _ => by simp)⟩
      change rowValue g (inputRowAt n.depth (bfFamily j) (vs.getD j.val noInput) s.val) ≠ _
      rwa [eq]

end
end MldsaGkr.Proof.Protocol

