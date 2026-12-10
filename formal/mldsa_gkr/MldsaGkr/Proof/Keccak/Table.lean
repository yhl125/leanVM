import MldsaGkr.Bridge.PhysicalKeccak.Schedule
import MldsaGkr.Verifier.FrontFacts
import LeanVM.Protocol.Keccak.Gkr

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
    Vector.getElem_ofFn, K.lane, K.ofLane, BF64.ofBitVec, Nat.mod_eq_of_lt t.isLt,
    StatementLeaf.position, stepCount, n.pow_depth]
  apply congrArg (PhysicalKeccak.stack n g)
  ring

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

theorem entry_of_zeroOn {inst out : List E} (hi : inst.length = height n)
    (ho : outClaimsTrueMid (height n) (qk n g) inst out)
    (hm : midAgree (height n) (qk n g) inst) (hw : wireTrue n g inst out) :
    ZeroOn (delta n g) inst (n.depth+13) := by
  intro u hu
  unfold foldT
  rw [hi]
  simp_rw [Finset.sum_congr rfl (fun x (hx : x ∈ range (2^(height n))) =>
    congrArg (eqAt inst x * ·) (delta_index n g x u (Finset.mem_range.mp hx)))]
  by_cases hl : u/2 < 25
  · by_cases he : u%2 = 0
    · simpa only [deltaAt, hl, he, ↓reduceIte, mul_add, sum_add_distrib, stepMle,
        add_eq_zero_iff_E] using hm (u/2) hl
    · simpa only [deltaAt, hl, he, ↓reduceIte, mul_add, sum_add_distrib, stepMle,
        add_eq_zero_iff_E] using (ho (u/2) hl).trans (hw (u/2) hl)
  · simp [deltaAt,hl]

end MldsaGkr.Proof.Keccak
