import MldsaGkr.Proof.Keccak.Table
import MldsaGkr.Proof.Sets.Verify

namespace MldsaGkr.Proof.Keccak.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant params_variant)
open Bridge.Sets (Stack slots position state)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier Finset

variable (p : Params) (hp : Wide p) (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth))

theorem stepCount : 2^(Verifier.Sets.height (variant p hp) n) = 2^n.depth * slots p := by
  have eq := Verifier.Sets.stepCount (variant p hp) n
  rwa [← n.pow_depth, params_variant] at eq

def qk (a : ℕ) : K :=
  if h : a < 2^n.depth * 131072 then K.ofLane ⟨g ⟨a,h⟩⟩ else 0

/-- The output tap at actual stack words and public literals. -/
def wired (i t l : ℕ) : UInt64 :=
  (Verifier.Sets.output (variant p hp) n.val n.depth i t l
    (fun j a => ofK (qk n g (j + 2^n.depth*a))) eOfNat).c0.lane

private def project (x : E) := ofK x.c0

private theorem pure_id {α} (a : α) : (pure a : Id α) = a := rfl

/-- The other two coefficients vanish, so the raw lane recovers the entire tap. -/
theorem wired_exact (i t l : ℕ) :
    ofK (K.ofLane (wired p hp n g i t l)) = Verifier.Sets.output (variant p hp) n.val n.depth i t l
      (fun j a => ofK (qk n g (j + 2^n.depth*a))) eOfNat := by
  let word := fun j a => ofK (qk n g (j + 2^n.depth*a))
  have add (a b : E) : project (a+b) = project a + project b := ofK_add ..
  have z : project 0 = 0 := rfl
  have lit (a : Nat) : project (eOfNat a) = eOfNat a := rfl
  have tap (j a) : project (word j a) = word j a := rfl
  have block (u : ℕ) : project (Verifier.Sets.block (variant p hp) n.val n.depth i u l word eOfNat) =
      Verifier.Sets.block (variant p hp) n.val n.depth i u l word eOfNat := by
    delta Verifier.Sets.block
    simp only [Id.run, pure_id, apply_ite project, add, z, lit, tap]
  change project (Verifier.Sets.output (variant p hp) n.val n.depth i t l word eOfNat) =
    Verifier.Sets.output (variant p hp) n.val n.depth i t l word eOfNat
  delta Verifier.Sets.output
  dsimp only [Id.run, pure_id]
  by_cases hm : t%8 < 6
  · rw [ite_eq_left hm]
    simp only [apply_ite project, tap, lit]
  rw [ite_eq_right hm]
  let a := Verifier.Sets.params (variant p hp)
  let b := 2*(t/8)+t%2
  by_cases hn : b > Bridge.Sets.nodeStart a
  · rw [ite_eq_left hn]
    rfl
  rw [ite_eq_right hn]
  by_cases hc : b+1 = Bridge.Sets.ballStart a ∧ l < a.challengeBytes/8
  · rw [ite_eq_left hc]
    rfl
  rw [ite_eq_right hc]
  cases ((Verifier.Sets.starts (variant p hp)).tail ++ [Bridge.Sets.nodeStart a+1]).idxOf? (b+1)
  · simp only [add, block, tap]
  · rfl

/-- An unused position has the permutation of zero on its output wire. -/
theorem wired_unused (i t l : ℕ) (off : ¬Bridge.Sets.liveSlot p t) :
    wired p hp n g i t l = Verifier.Sets.zeroOutput[l]! := by
  delta wired Verifier.Sets.output
  dsimp only [Id.run, pure_id]
  rw [params_variant]
  delta Bridge.Sets.liveSlot at off
  by_cases hm : t%8 < 6
  · rw [ite_eq_left hm] at off ⊢
    rw [ite_eq_left (show t/8 ≥ Bridge.Sets.streams p by omega)]
    exact UInt64.ofNat_toNat
  · rw [ite_eq_right hm] at off ⊢
    rw [ite_eq_left (show 2*(t/8)+t%2 > Bridge.Sets.nodeStart p by omega)]
    exact UInt64.ofNat_toNat

theorem unused_slot (i : Fin (2^n.depth)) (t : Fin (slots p))
    (rounds : Bridge.Sets.Rounds p (position g i)) (off : ¬Bridge.Sets.liveSlot p t) :
    state p (position g i) t 0 = Vector.replicate 25 0 ∧
    ∀ l : Fin 25, (Bridge.Sets.out p (position g i) t)[l.val] = wired p hp n g i t l := by
  refine ⟨rounds.dummy t t.isLt off, ?_⟩
  intro l
  rw [rounds.filler t t.isLt off, ← Bridge.Sets.joined, wired_unused p hp n g i t l off,
    getElem!_pos Verifier.Sets.zeroOutput l.val l.isLt]
  delta MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom
  rw [← List.foldl_append]
  rfl

def wiredK (x l : ℕ) : K :=
  K.ofLane (wired p hp n g (x % 2^n.depth) (x / 2^n.depth) l)

def deltaAt (x u : ℕ) : E :=
  let l := u/2
  if l < 25 then
    if u%2 = 0 then
      ofK (laneWord (roundsFrom 0 12 (inState (Verifier.Sets.height (variant p hp) n) (qk n g) 0 x)) l) +
        ofK (qk n g (x + 2^(Verifier.Sets.height (variant p hp) n)*(25+l)))
    else
      ofK (laneWord (roundsFrom 12 12 (inState (Verifier.Sets.height (variant p hp) n) (qk n g) 1 x)) l) +
        ofK (wiredK p hp n g x l)
  else 0

def delta (a : ℕ) :=
  let steps := 2^(Verifier.Sets.height (variant p hp) n)
  deltaAt p hp n g (a % steps) (a / steps)

theorem delta_index (x u : ℕ) (hx : x < 2^(Verifier.Sets.height (variant p hp) n)) :
    delta p hp n g (x + 2^(Verifier.Sets.height (variant p hp) n)*u) = deltaAt p hp n g x u := by
  simp [delta, Nat.add_mul_div_left, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]

theorem qk_position (i : Fin (2^n.depth)) (a : ℕ) (ha : a < 131072) :
    (qk n g (i.val+2^n.depth*a)).lane = position g i a := by
  have lt : i.val+2^n.depth*a < 2^n.depth*131072 := calc
    _ < 2^n.depth*(a+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ ha
  delta qk position
  rw [dite_eq_left lt,dite_eq_left ha]

theorem state_index (i : Fin (2^n.depth)) (t : Fin (slots p)) (m : Fin 2) :
    inState (Verifier.Sets.height (variant p hp) n) (qk n g) m (i.val+2^n.depth*t.val) = state p (position g i) t m := by
  apply Vector.ext
  intro l hl
  have small : t.val + slots p * (25*m.val+l) < 131072 := by
    have ht := t.isLt
    have hm := m.isLt
    have hs : slots p ≤ 512 := by rcases hp with rfl|rfl <;> decide
    have := Nat.mul_le_mul hs (show 25*m.val+l ≤ 49 by omega)
    omega
  delta inState state
  simp only [Vector.getElem_ofFn, stepCount p hp, ← qk_position n g i _ small]
  congr 2
  ring

private theorem lane_embed (a b : UInt64) :
    ofK (K.ofLane a) + ofK (K.ofLane b) = 0 ↔ a = b :=
  add_eq_zero_iff_E.trans ⟨fun h => congrArg K.lane (ofK_injective h), congrArg (fun x => ofK (K.ofLane x))⟩

private theorem table_slots (i : Fin (2^n.depth)) (t : Fin (slots p)) (l : Fin 25) :
    let x := i.val + 2^n.depth*t.val
    (deltaAt p hp n g x (2*l.val) = 0 ↔
      (state p (position g i) t 1)[l.val] =
        (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 0 12 (state p (position g i) t 0))[l.val]) ∧
    (deltaAt p hp n g x (2*l.val+1) = 0 ↔
      (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 12 12 (state p (position g i) t 1))[l.val] =
        wired p hp n g i t l.val) := by
  have pos : 0 < 2^n.depth := Nat.two_pow_pos _
  have laneMid := lane_inState (Verifier.Sets.height (variant p hp) n) (qk n g) 1 (i.val+2^n.depth*t.val) l.isLt
  have s0 : inState (Verifier.Sets.height (variant p hp) n) (qk n g) 0 (i.val+2^n.depth*t.val) = _ := state_index p hp n g i t 0
  have s1 : inState (Verifier.Sets.height (variant p hp) n) (qk n g) 1 (i.val+2^n.depth*t.val) = _ := state_index p hp n g i t 1
  rw [s1, LeanVM.Protocol.KeccakGkr.lane_eq _ l.isLt, Nat.mul_one] at laneMid
  dsimp only
  simp only [deltaAt, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right, show 1/2 = 0 by decide, Nat.one_mod, Nat.add_zero, l.isLt, ↓reduceIte,
    s0, s1, laneWord, LeanVM.Protocol.KeccakGkr.lane_eq _ l.isLt]
  constructor
  · rw [add_eq_zero_iff_E, ofK_injective.eq_iff, eq_comm]
    exact ⟨fun h => laneMid.trans (congrArg K.lane h),fun h => congrArg K.ofLane (laneMid.symm.trans h)⟩
  · simp [wiredK, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt,
      lane_embed]

theorem keccak_table_iff :
    ((∀ (i : Fin (2^n.depth)) (t : Fin (slots p)) (l : Fin 25), (state p (position g i) t 1)[l.val] =
      (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 0 12 (state p (position g i) t 0))[l.val]) ∧
     (∀ (i : Fin (2^n.depth)) (t : Fin (slots p)) (l : Fin 25),
      (MldsaGkr.PermutationSpec.Protocol.KeccakGkr.roundsFrom 12 12 (state p (position g i) t 1))[l.val] =
        wired p hp n g i t l.val)) ↔ ZeroOn (delta p hp n g) [] ((Verifier.Sets.height (variant p hp) n)+6) := by
  rw [zeroOn_nil]
  have dim : 2^((Verifier.Sets.height (variant p hp) n)+6) = 2^(Verifier.Sets.height (variant p hp) n)*64 := by rw [pow_add]; rfl
  have pos : 0 < 2^n.depth := Nat.two_pow_pos _
  constructor
  · rintro ⟨first,second⟩ a ha
    let x := a % 2^(Verifier.Sets.height (variant p hp) n)
    let u := a / 2^(Verifier.Sets.height (variant p hp) n)
    have hx : x < 2^n.depth*slots p := stepCount p hp n ▸ Nat.mod_lt a (Nat.two_pow_pos _)
    let i : Fin (2^n.depth) := ⟨x % 2^n.depth, Nat.mod_lt _ pos⟩
    let t : Fin (slots p) := ⟨x / 2^n.depth, (Nat.div_lt_iff_lt_mul pos).2 (by simpa [Nat.mul_comm] using hx)⟩
    have eq : i.val+2^n.depth*t.val = x := Nat.mod_add_div ..
    change deltaAt p hp n g x u = 0
    by_cases hl : u/2 < 25
    · let l : Fin 25 := ⟨u/2,hl⟩
      have slots := table_slots p hp n g i t l
      dsimp only at slots
      rw [eq] at slots
      rcases Nat.mod_two_eq_zero_or_one u with he|ho
      · rw [show u = 2*l.val by dsimp [l]; lia]; exact slots.1.mpr (first i t l)
      · rw [show u = 2*l.val+1 by dsimp [l]; lia]; exact slots.2.mpr (second i t l)
    · simp [deltaAt,hl]
  · intro hz
    have slots (i : Fin (2^n.depth)) (t : Fin (slots p)) (u : ℕ) (hu : u < 64) :
        deltaAt p hp n g (i.val+2^n.depth*t.val) u = 0 := by
      have hx : i.val+2^n.depth*t.val < 2^(Verifier.Sets.height (variant p hp) n) := by
        rw [stepCount p hp]; calc
          _ < 2^n.depth*(t.val+1) := by rw [Nat.mul_succ]; lia
          _ ≤ _ := Nat.mul_le_mul_left _ t.isLt
      rw [← delta_index p hp n g _ _ hx]
      apply hz
      rw [dim]
      calc
        _ < 2^(Verifier.Sets.height (variant p hp) n)*(u+1) := by rw [Nat.mul_succ]; lia
        _ ≤ _ := Nat.mul_le_mul_left _ hu
    exact ⟨fun i t l => (table_slots p hp n g i t l).1.mp (slots i t _ (by have := l.isLt; lia)),
      fun i t l => (table_slots p hp n g i t l).2.mp (slots i t _ (by have := l.isLt; lia))⟩

def wireTrue (inst out : List E) := ∀ l < 25, out.getD l 0 = stepMle (Verifier.Sets.height (variant p hp) n) inst (wiredK p hp n g · l)

def outDelta (inst out : List E) := win 0 25 fun l =>
  laneAt (Verifier.Sets.height (variant p hp) n) inst (segState (Verifier.Sets.height (variant p hp) n) (qk n g) 1 12) l + out.getD l 0

def midDelta (inst : List E) := win 0 25 fun l =>
  laneAt (Verifier.Sets.height (variant p hp) n) inst (segState (Verifier.Sets.height (variant p hp) n) (qk n g) 0 12) l +
  laneAt (Verifier.Sets.height (variant p hp) n) inst (inState (Verifier.Sets.height (variant p hp) n) (qk n g) 1) l

theorem lane_zero_full {inst out a : List E} (ho : out.length = 25) (ha : a.length = 5) :
    (ZeroOn (outDelta p hp n g inst out) a 5 ∧ ZeroOn (midDelta p hp n g inst) a 5) ↔
    (OutTrue (Verifier.Sets.height (variant p hp) n) (qk n g) inst (Verifier.laneClaim a out) ∧
     MidTrue (Verifier.Sets.height (variant p hp) n) (qk n g) inst (Verifier.laneClaim a out).1) := by
  have hd := dot_eqKernel a out (by rw [ho,ha]; decide)
  rw [ho] at hd
  simp only [zeroOn_full _ ha,outDelta,midDelta,sum_win _ (by decide : 0+25 ≤ 2^5),
    Nat.zero_add,mul_add,sum_add_distrib,add_eq_zero_iff_E,OutTrue,MidTrue,Verifier.laneClaim,
    lane_weights_sum _ _ _ ha,hd]

theorem lane_zero_entry {inst out : List E} (hi : inst.length = (Verifier.Sets.height (variant p hp) n))
    (ho : ZeroOn (outDelta p hp n g inst out) [] 5)
    (hm : ZeroOn (midDelta p hp n g inst) [] 5)
    (hw : wireTrue p hp n g inst out) :
    ZeroOn (delta p hp n g) inst ((Verifier.Sets.height (variant p hp) n)+6) := by
  intro u _
  unfold foldT
  rw [hi]
  simp_rw [Finset.sum_congr rfl (fun x (hx : x ∈ range (2^(Verifier.Sets.height (variant p hp) n))) =>
    congrArg (eqAt inst x * ·) (delta_index p hp n g x u (Finset.mem_range.mp hx)))]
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

end MldsaGkr.Proof.Keccak.Sets
