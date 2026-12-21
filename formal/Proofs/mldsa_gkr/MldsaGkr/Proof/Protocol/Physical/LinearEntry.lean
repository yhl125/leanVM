import MldsaGkr.Proof.Protocol.LinearEntry
import MldsaGkr.Proof.Protocol.Physical.LinearKeccak
import MldsaGkr.Proof.Protocol.Physical.StageGeometry
import MldsaGkr.Proof.Protocol.Physical.FrontData
import MldsaGkr.Proof.Protocol.Physical.LinearMatrix

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
noncomputable section
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open Verifier.Sets (Kind Candidate Subject)
open Bridge.Sets (position)
variable (V : Variant)

def bfFamily (f : Fin 3) : Kind :=
  if f.val=0 then .sixteen else if f.val=1 then .eight else .single

theorem bf_ne (j : Fin 3) : (bfFamily j).family ≠ .pw := by
  fin_cases j <;> decide

def inputRowAt (p : Nat) (f : Kind) (c : InputsMsg) (s : Nat) :=
  Family.familyRowAt V p f c.1 (c.2.getD s 0) s

def publicRows (n p : Nat) (d : Verifier.Digest) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) : Claims V p where
  head := headRow V n p
  digest := digestRow V p d
  scalar term := match term with
    | .outLane l => laneRow V n p k l
    | .middle => 0
    | .opening j => openingRow (os.getD j.val noOpening)
    | .stage f s => inputRowAt V p (bfFamily f) (vs.getD f.val noInput) s.val
    | .pwClaim => inputRowAt V p .pointwise (vs.getD 3 noInput) 0
    | .wiring _ => 0

private theorem input_disagrees {p h} (he : p=4+h) (g : Bridge.Sets.Stack (2^p)) (f : Kind)
    (v : InputsMsg) (bad : inputWrong V f (he ▸ g) v.1 v.2) :
    if f.family = .pw then rowValue g (inputRowAt V p f v 0) ≠ 0
    else ∃ s : Fin 8, rowValue g (inputRowAt V p f v s.val) ≠ 0 := by
  subst p
  obtain ⟨c,eq,check,wrong⟩ := bad
  rcases v with ⟨out,targets⟩
  dsimp only at eq check ⊢
  subst out

  by_cases pw : f.family = .pw
  · have e : f = .pointwise := by cases f <;> first | rfl | contradiction
    subst f
    rw [ite_eq_left pw,inputRowAt,Family.pw_row_truth]
    exact (not_congr add_eq_zero_iff_E).mpr
      (pw_target_false c (Family.inputs V g .pointwise) targets check wrong)
  · rw [ite_eq_right pw]
    obtain ⟨s,hs⟩ := bf_target_false pw c (Family.inputs V g f) targets check wrong
    refine ⟨s,?_⟩
    rw [inputRowAt,Family.bf_row_truth V _ _ pw]
    exact (not_congr add_eq_zero_iff_E).mpr hs

private theorem target_indices {vs : List InputsMsg} (len : vs.length=4) {f v} (mem : (f,v) ∈ families.zip vs) :
    (f = .pointwise ∧ vs.getD 3 noInput = v) ∨
    ∃ j : Fin 3, bfFamily j = f ∧ vs.getD j.val noInput = v := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have hi' : i<4 := by delta families Verifier.Sets.families at hi; simpa [len] using hi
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


variable (P : Params) (hp : Wide P)

set_option maxHeartbeats 1400000 in
private theorem wire_failure (n : Subject (variant P hp)) (q : Candidate n.toShape) (d : Verifier.Digest)
    (rows : Claims (variant P hp) n.depth)
    (heads : rows.head = headRow (variant P hp) n.val n.depth)
    (digest : rows.digest = digestRow (variant P hp) n.depth d)
    (bad : ¬keptWire P hp n d q) :
    ∃ t, FalseTerm (selectedStack P hp n q) rows t := by
  by_contra! all
  let g := selectedStack P hp n q
  have zero (s : Fin 19) : discrepancy g rows (.wiring s) = 0 :=
    Classical.not_not.mp (all _)
  apply bad
  constructor
  · intro i
    change Reduction.Sets.LinearBits P (position g i)
    refine (congrArg (fun a => Reduction.Sets.LinearBits a (position g i)) (params_variant P hp)).mp ?_
    apply LocalWiring.linearBits
    intro id hid j hj
    have lt : id < 19 := by
      have bound : ∀ t ∈ Verifier.Sets.flatIds, t < 19 := by decide
      exact bound id hid
    have e := zero ⟨id,lt⟩
    simp only [discrepancy,gather,hid,dite_true] at e
    have b := at_vertex e i ⟨j,hj⟩
    rw [familyRow,LocalWiring.row_value] at b
    exact b
  · apply wire_truth P hp n.toShape g d
    · have e := zero 17
      change LinearConsistency.weighted (d:=11) (p:=n.depth) (by decide)
        (fun i j => rowValue g (rows.head i j)) = 0 at e
      rw [heads] at e
      exact at_vertex e
    · have e := zero 18
      change LinearConsistency.weighted (d:=2) (p:=n.depth) (by decide)
        (fun i j => rowValue g (if i.val=0 then rows.digest j else 0)) = 0 at e
      rw [digest] at e
      intro j
      exact at_vertex e ⟨0,Nat.two_pow_pos _⟩ j

private def nonwire {v} : ThetaTerm v → Prop
  | .wiring _ => False
  | _ => True

theorem linear_entry (n : Subject (variant P hp)) {h} (he : n.depth = 4+h) (d : Verifier.Digest) (q : Candidate n.toShape)
    (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg)
    (ho : openingShape (variant P hp) n.depth os) (hk : keccakShape P hp n.depth k) (hl : vs.length=4)
    (bad : afterFamilies P hp n he d q os k vs) :
    let g := selectedStack P hp n q
    let rows := publicRows (variant P hp) n.val n.depth d os k vs
    ¬slicesTrue (Verifier.Sets.height (variant P hp) n.toShape) (Keccak.Sets.qk n.toShape g) k.point k.slices ∨
      ∃ t, FalseTerm g rows t := by
  let g := selectedStack P hp n q
  let rows := publicRows (variant P hp) n.val n.depth d os k vs
  have outs (t : ThetaTerm (variant P hp)) (hw : rowValue g (rows.scalar t) ≠ 0) (notWire : nonwire t) :
      FalseTerm g rows t := by
    cases t <;> first | exact fun e => hw (MvPolynomial.C_eq_zero.mp e) | exact False.elim notWire
  rcases bad with (wiring|opens|keccak)|⟨⟨f,v⟩,mem,wrong⟩
  · exact Or.inr (wire_failure P hp n q d rows rfl rfl wiring)
  · obtain ⟨o,hit,wrong⟩ := opens
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hit
    let t : Fin (layout (variant P hp)).openings := ⟨j,ho.1 ▸ hj⟩
    refine Or.inr ⟨.opening t,outs _ ?_ True.intro⟩
    change rowValue g (openingRow (os.getD j noOpening)) ≠ 0
    rw [List.getD_eq_getElem _ _ hj,eq,opening_row_value,ne_eq,add_eq_zero_iff_E]
    exact wrong
  · by_cases sl : slicesTrue (Verifier.Sets.height (variant P hp) n.toShape) (Keccak.Sets.qk n.toShape g) k.point k.slices
    · right
      have wire : ¬Keccak.Sets.wireTrue P hp n.toShape g k.inst k.out := fun pass => keccak ⟨sl,pass⟩
      unfold Keccak.Sets.wireTrue at wire
      push Not at wire
      obtain ⟨l,lt,w⟩ := wire
      let lane : Fin 25 := ⟨l,lt⟩
      refine ⟨.outLane lane,outs _ ?_ True.intro⟩
      change rowValue (selectedStack P hp n q) (laneRow (variant P hp) n.val n.depth k lane) ≠ 0
      rw [lane_row_value P hp n.toShape g,ne_eq,add_eq_zero_iff_E,Keccak.SetsLinear.laneValue_eq P hp n.toShape g hk.1.1]
      exact w
    · exact Or.inl sl
  · right
    have hw := input_disagrees (variant P hp) he g f v wrong
    rcases target_indices hl mem with ⟨rfl,eq⟩|⟨j,rfl,eq⟩
    · refine ⟨.pwClaim,outs _ ?_ True.intro⟩
      change rowValue g (inputRowAt (variant P hp) n.depth .pointwise (vs.getD 3 noInput) 0) ≠ _
      rw [eq]
      exact hw
    · have ne := bf_ne j
      obtain ⟨s,hs⟩ := (by simpa only [ite_eq_right ne] using hw : ∃ s : Fin 8, _)
      refine ⟨.stage j s,outs _ ?_ True.intro⟩
      change rowValue g (inputRowAt (variant P hp) n.depth (bfFamily j) (vs.getD j.val noInput) s.val) ≠ _
      rwa [eq]

end
end MldsaGkr.Proof.Protocol.Physical
