import MldsaGkr.Bridge.PhysicalKeccak.Schedule
import MldsaGkr.Verifier.FrontFacts
import LeanVM.Protocol.Keccak.Phase

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge
open StatementTree (Shape)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset

variable (n : StatementTree.Shape) (g : Records.Stack n.size)

abbrev height := n.depth + 7

theorem stepCount : 2^(height n) = n.size * 128 := by rw [height, pow_add, n.pow_depth]; rfl

def qk (a : ℕ) : K := K.ofLane (PhysicalKeccak.stack n g a)

def wiredK (x l : ℕ) : K :=
  K.ofLane (PhysicalKeccak.wired n g ⟨x % n.size, Nat.mod_lt _ (by unfold StatementTree.Shape.size; lia)⟩
    (x / n.size) l)

def deltaAt (x u : ℕ) : E :=
  let l := u/2
  if l < 25 then
    if u%2 = 0 then
      ofK (laneWord (roundsFrom 0 12 (inState (height n) (qk n g) 0 x)) l) +
        ofK (qk n g (x + 2^(height n)*(25+l)))
    else
      ofK (laneWord (roundsFrom 12 12 (inState (height n) (qk n g) 1 x)) l) +
        ofK (wiredK n g x l)
  else 0

def delta (a : ℕ) := deltaAt n g (a % 2^(height n)) (a / 2^(height n))

theorem delta_index (x u : ℕ) (hx : x < 2^(height n)) :
    delta n g (x + 2^(height n)*u) = deltaAt n g x u := by
  simp [delta, Nat.add_mul_div_left, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]

private theorem state_index (i : Fin n.size) (t : Fin 128) (m : Fin 2) :
    inState (height n) (qk n g) m (i.val+n.size*t.val) = PhysicalKeccak.state n g i t m := by
  apply Vector.ext
  intro l hl
  simp only [inState, qk, PhysicalKeccak.state, SignatureHash.stateAt, Permutation.committedState,
    Vector.getElem_ofFn, Nat.mod_eq_of_lt t.isLt,
    StatementLeaf.position, stepCount, n.pow_depth]
  apply congrArg (PhysicalKeccak.stack n g)
  ring

theorem _root_.MldsaGkr.add_eq_zero_iff_E {a b : E} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

private theorem lane_embed (a b : UInt64) :
    ofK (K.ofLane a) + ofK (K.ofLane b) = 0 ↔ a = b :=
  add_eq_zero_iff_E.trans ⟨fun h => congrArg K.lane (ofK_injective h), congrArg (fun x => ofK (K.ofLane x))⟩

private theorem table_slots (i : Fin n.size) (t : Fin 128) (l : Fin 25) :
    let x := i.val + n.size*t.val
    (deltaAt n g x (2*l.val) = 0 ↔
      (PhysicalKeccak.state n g i t 1)[l.val] =
        (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 0 12 (PhysicalKeccak.state n g i t 0))[l.val]) ∧
    (deltaAt n g x (2*l.val+1) = 0 ↔
      (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 12 12 (PhysicalKeccak.state n g i t 1))[l.val] =
        PhysicalKeccak.wired n g i t l.val) := by
  have pos : 0 < n.size := by unfold StatementTree.Shape.size; lia
  have laneMid := lane_inState (height n) (qk n g) 1 (i.val+n.size*t.val) l.isLt
  have s0 : inState (height n) (qk n g) 0 (i.val+n.size*t.val) = _ := state_index n g i t 0
  have s1 : inState (height n) (qk n g) 1 (i.val+n.size*t.val) = _ := state_index n g i t 1
  rw [s1, LeanVM.Protocol.KeccakGkr.lane_eq _ l.isLt, Nat.mul_one] at laneMid
  dsimp only
  simp only [deltaAt, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right, show 1/2 = 0 by decide, Nat.one_mod, Nat.add_zero, l.isLt, ↓reduceIte,
    s0, s1, laneWord, LeanVM.Protocol.KeccakGkr.lane_eq _ l.isLt]
  constructor
  · rw [qk] at laneMid ⊢
    change _ = PhysicalKeccak.stack n g _ at laneMid
    rw [lane_embed, ← laneMid, eq_comm]
  · simp [wiredK, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt,
      lane_embed]

theorem keccak_table_iff :
    ((∀ (i : Fin n.size) (t : Fin 128) (l : Fin 25), (PhysicalKeccak.state n g i t 1)[l.val] =
      (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 0 12 (PhysicalKeccak.state n g i t 0))[l.val]) ∧
     (∀ (i : Fin n.size) (t : Fin 128) (l : Fin 25),
      (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 12 12 (PhysicalKeccak.state n g i t 1))[l.val] =
        PhysicalKeccak.wired n g i t l.val)) ↔ ZeroOn (delta n g) [] (n.depth+13) := by
  rw [zeroOn_nil]
  have dim : 2^(n.depth+13) = 2^(height n)*64 := by rw [show n.depth+13 = height n+6 by rfl, pow_add]; rfl
  have pos : 0 < n.size := by unfold StatementTree.Shape.size; lia
  constructor
  · rintro ⟨first,second⟩ a ha
    let x := a % 2^(height n)
    let u := a / 2^(height n)
    have hx : x < n.size*128 := stepCount n ▸ Nat.mod_lt a (Nat.two_pow_pos _)
    let i : Fin n.size := ⟨x % n.size, Nat.mod_lt _ pos⟩
    let t : Fin 128 := ⟨x / n.size, (Nat.div_lt_iff_lt_mul pos).2 (by simpa [Nat.mul_comm] using hx)⟩
    have eq : i.val+n.size*t.val = x := Nat.mod_add_div ..
    change deltaAt n g x u = 0
    by_cases hl : u/2 < 25
    · let l : Fin 25 := ⟨u/2,hl⟩
      have slots := table_slots n g i t l
      dsimp only at slots
      rw [eq] at slots
      rcases Nat.mod_two_eq_zero_or_one u with he|ho
      · rw [show u = 2*l.val by dsimp [l]; lia]; exact slots.1.mpr (first i t l)
      · rw [show u = 2*l.val+1 by dsimp [l]; lia]; exact slots.2.mpr (second i t l)
    · simp [deltaAt,hl]
  · intro hz
    have slots (i : Fin n.size) (t : Fin 128) (u : ℕ) (hu : u < 64) :
        deltaAt n g (i.val+n.size*t.val) u = 0 := by
      have hx : i.val+n.size*t.val < 2^(height n) := by
        rw [stepCount]; calc
          _ < n.size*(t.val+1) := by rw [Nat.mul_succ]; lia
          _ ≤ _ := Nat.mul_le_mul_left _ t.isLt
      rw [← delta_index _ _ _ _ hx]
      apply hz
      rw [dim]
      calc
        _ < 2^(height n)*(u+1) := by rw [Nat.mul_succ]; lia
        _ ≤ _ := Nat.mul_le_mul_left _ hu
    exact ⟨fun i t l => (table_slots n g i t l).1.mp (slots i t _ (by have := l.isLt; lia)),
      fun i t l => (table_slots n g i t l).2.mp (slots i t _ (by have := l.isLt; lia))⟩

def wireTrue (inst out : List E) := ∀ l < 25, out.getD l 0 = stepMle (height n) inst (wiredK n g · l)

open LeanVM.Protocol.Verifier

theorem outWord_lane (st : KeccakState) {l : ℕ} (hl : l < 25) :
    outWord st l = laneWord st l := by
  simp [outWord,outputWordWindows,hl,wordOf,laneWord]

def laneAt (h : ℕ) (inst : List E) (st : ℕ → KeccakState) (l : ℕ) :=
  stepMle h inst (fun x => laneWord (st x) l)

theorem lane_weights_sum (h : ℕ) (inst : List E) (st : ℕ → KeccakState) {a : List E}
    (ha : a.length = 5) :
    wSum h inst (keccakOutputWeights ((eqKernel a).take 25)) st =
      ∑ l ∈ range 25, eqAt a l * laneAt h inst st l := by
  rw [wSum_outputWeights, ← sum_subset (range_mono (by decide : 25 ≤ keccakOutputWords))]
  · refine sum_congr rfl fun l hl => ?_
    have lt := mem_range.mp hl
    rw [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left lt,
      ← List.getD_eq_getElem?_getD,eqKernel_getD,ha,ite_eq_left (by lia)]
    simp only [outWord_lane _ lt,laneAt]
  · intro l _ hl
    simp [List.getD_eq_getElem?_getD,show ¬l < 25 from mt mem_range.mpr hl]

theorem empty_in_true (h : ℕ) (col : ℕ → K) (inst : List E) : InTrue h col inst ([],0) := by
  simp [InTrue,InComb,List.getD_eq_getElem?_getD]

def outDelta (inst out : List E) := win 0 25 fun l =>
  laneAt (height n) inst (segState (height n) (qk n g) 1 12) l + out.getD l 0

def midDelta (inst : List E) := win 0 25 fun l =>
  laneAt (height n) inst (segState (height n) (qk n g) 0 12) l +
  laneAt (height n) inst (inState (height n) (qk n g) 1) l

theorem lane_zero_full {inst out a : List E} (ho : out.length = 25) (ha : a.length = 5) :
    (ZeroOn (outDelta n g inst out) a 5 ∧ ZeroOn (midDelta n g inst) a 5) ↔
    (OutTrue (height n) (qk n g) inst (Verifier.laneClaim a out) ∧
     MidTrue (height n) (qk n g) inst (Verifier.laneClaim a out).1) := by
  have hd := dot_eqKernel a out (by rw [ho,ha]; decide)
  rw [ho] at hd
  simp only [zeroOn_full _ ha,outDelta,midDelta,sum_win _ (by decide : 0+25 ≤ 2^5),
    Nat.zero_add,mul_add,sum_add_distrib,add_eq_zero_iff_E,OutTrue,MidTrue,Verifier.laneClaim,
    lane_weights_sum _ _ _ ha,hd]

theorem lane_zero_entry {inst out : List E} (hi : inst.length = height n)
    (ho : ZeroOn (outDelta n g inst out) [] 5)
    (hm : ZeroOn (midDelta n g inst) [] 5)
    (hw : wireTrue n g inst out) :
    ZeroOn (delta n g) inst (n.depth+13) := by
  intro u _
  unfold foldT
  rw [hi]
  simp_rw [Finset.sum_congr rfl (fun x (hx : x ∈ range (2^(height n))) =>
    congrArg (eqAt inst x * ·) (delta_index n g x u (Finset.mem_range.mp hx)))]
  by_cases hl : u/2 < 25
  · have lt : u/2 < 2^5 := by lia
    by_cases he : u%2 = 0
    · have m := (zeroOn_nil ..).mp hm _ lt
      simp [midDelta,win,hl,laneAt,laneWord,lane_inState _ _ _ _ hl,segState] at m
      simpa only [deltaAt,hl,he,↓reduceIte,mul_add,sum_add_distrib,stepMle,laneWord] using m
    · have o := (zeroOn_nil ..).mp ho _ lt
      simp only [outDelta,win,Nat.zero_add,Nat.sub_zero,Nat.zero_le,true_and,hl,↓reduceIte,laneAt,hw _ hl,segState,Nat.mul_one] at o
      simpa only [deltaAt,hl,he,↓reduceIte,mul_add,sum_add_distrib,stepMle] using o
  · simp [deltaAt,hl]

end MldsaGkr.Proof.Keccak
