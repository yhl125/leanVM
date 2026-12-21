import MldsaGkr.Bridge.Sets.Stack
import MldsaGkr.Bridge.Permutation
import MldsaGkr.Bridge.SamplerStreams.Squeeze
import MldsaGkr.Bridge.SignatureHash.Wiring
import MldsaGkr.Bridge.StatementLeaf.Sponge

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.PermutationSpec.Protocol.KeccakGkr
open SignatureHash (padded absorb firstBytes laneByte slot)
open StatementTree (Wire keccak256)

variable (p : Params) (v : View)
def slots := pickSet p 256 512
def streams := p.k*p.l
def trCount := pickSet p 15 20
def chCount := pickSet p 7 9
def leafCount := pickSet p 16 20
def ballStart := trCount p + 1 + chCount p
def leafStart := ballStart p + 2
def nodeStart := leafStart p + leafCount p

def state (t half : Nat) : KeccakState :=
  Vector.ofFn fun l => v (t + slots p*(25*half+l.val))

def terminal (e : Nat) : KeccakState :=
  Vector.ofFn fun l =>
    let j := 25*e+l.val
    v (j/14+slots p*(50+j%14))

def out (t : Nat) := roundsFrom 12 12 (state p v t 1)

def liveSlot (t : Nat) :=
  if t%8 < 6 then t/8 < streams p else 2*(t/8)+(t%8-6) ≤ nodeStart p

structure Rounds : Prop where
  mid : ∀ t < slots p, state p v t 1 = roundsFrom 0 12 (state p v t 0)
  dummy : ∀ t < slots p, ¬ liveSlot p t → state p v t 0 = Vector.replicate 25 0

-- The permutation theorem is independent of the number of physical slots.
theorem joined (a : KeccakState) : roundsFrom 12 12 (roundsFrom 0 12 a) = keccakF1600 a := by
  let f (w : Nat) := if w/128 < 25 then a[w/128]! else (roundsFrom 0 12 a)[w/128-25]!
  have at0 : Permutation.committedState (p := 0) f 0 0 0 = a := by
    apply Vector.ext
    intro l hl
    simp [Permutation.committedState, f]
  have at1 : Permutation.committedState (p := 0) f 0 0 1 = roundsFrom 0 12 a := by
    apply Vector.ext
    intro l hl
    simp [Permutation.committedState, f]
  exact (Permutation.permutation_eq_firstFamily (p := 0) f 0 0 _
    (at1.trans (congrArg _ at0.symm)) (congrArg _ at1.symm)).trans (congrArg _ at0)

variable {p v}
theorem Rounds.result (h : Rounds p v) (t : Nat) (ht : t < slots p) :
    out p v t = keccakF1600 (state p v t 0) := by
  rw [out, h.mid t ht, joined]

theorem Rounds.filler (h : Rounds p v) (t : Nat) (ht : t < slots p) (off : ¬liveSlot p t) :
    out p v t = keccakF1600 (Vector.replicate 25 0) := by
  rw [h.result t ht, h.dummy t ht off]

variable (p v)
def prev (start : Nat) : Nat → KeccakState
  | 0 => Vector.replicate 25 0
  | b+1 => out p v (slot (start+b))

structure Chain (start count : Nat) (mix : KeccakState → Nat → KeccakState)
    (last : KeccakState) : Prop where
  input : ∀ b < count, state p v (slot (start+b)) 0 = mix (prev p v start b) b
  final : last = prev p v start count

def shakeMix (rate : Nat) (m : Message) (a : KeccakState) (b : Nat) :=
  absorb a (fun j => (padded m (8*rate))[8*rate*b+j]!) (8*rate)

variable {p v}
theorem Chain.fold {s c : Nat} {mix : KeccakState → Nat → KeccakState} {last : KeccakState}
    (chain : Chain p v s c mix last) (rounds : Rounds p v) (fit : s+c ≤ nodeStart p+1)
    (hp : Rows.Parametric.Wide p)
    (f : KeccakState → KeccakState) (eq : ∀ a, keccakF1600 a = f a) :
    last = (List.range c).foldl (fun a b => f (mix a b)) (Vector.replicate 25 0) := by
  have bound : nodeStart p < 64 ∧ 256 ≤ slots p := by
    rcases hp with rfl|rfl <;> decide
  rw [chain.final]
  suffices ∀ u ≤ c, prev p v s u =
      (List.range u).foldl (fun a b => f (mix a b)) (Vector.replicate 25 0) from this c le_rfl
  intro u hu
  induction u with
  | zero => rfl
  | succ b ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, prev,
      rounds.result _ (by unfold slot; omega), chain.input b hu, eq, ih (by omega)]

theorem shake_chain {s c : Nat} {m : Message} {last : KeccakState} {len : Nat}
    (h : Chain p v s c (shakeMix 136 m) last) (rounds : Rounds p v)
    (hp : Rows.Parametric.Wide p) (fit : s+c ≤ nodeStart p+1)
    (size : (padded m 1088).size/1088 = c) (small : len ≤ 136) :
    firstBytes last len = SHAKE256Bits m len := by
  rw [SHAKE256Bits, SignatureHash.init_eq]
  dsimp only
  rw [show 8*136 = 1088 by rfl, size, SignatureHash.squeeze_eq _ _ small,
    h.fold rounds fit hp keccakF1600 (fun _ => rfl)]
  rfl

theorem statement_chain {s c : Nat} {wire : Wire} {last : KeccakState}
    (h : Chain p v s c (StatementLeaf.absorb (StatementLeaf.pad wire)) last)
    (rounds : Rounds p v) (hp : Rows.Parametric.Wide p) (fit : s+c ≤ nodeStart p+1)
    (size : (StatementLeaf.pad wire).size/136 = c) :
    StatementLeaf.digestBytes last = keccak256 wire := by
  have eq (a : KeccakState) : keccakF1600 a = LeanVM.Semantics.keccakF1600 a := by
    rw [← joined]
    unfold roundsFrom
    rw [← List.foldl_append]
    rfl
  rw [StatementLeaf.keccak_eq, size, h.fold rounds fit hp _ eq]
  rfl

theorem routes (hp : Rows.Parametric.Wide p) :
    (∀ s < streams p, ∀ b < 6, 8*s+b < slots p ∧ liveSlot p (8*s+b) ∧
      (8*s+b)/8 = s ∧ (8*s+b)%8 = b) ∧
    (∀ u ≤ nodeStart p, slot u < slots p ∧ liveSlot p (slot u) ∧
      6 ≤ slot u % 8 ∧ 2*(slot u/8)+(slot u%8-6) = u) ∧
    (∀ t < slots p, ∀ l < 25, t + slots p*(25+l) < slots p*50) ∧
    (∀ e < streams p+6, ∀ l < 25, let j := 25*e+l
      j/14 < slots p ∧ 50*slots p ≤ j/14+slots p*(50+j%14) ∧
      j/14+slots p*(50+j%14) < 64*slots p) := by
  have bound : 8*streams p ≤ slots p ∧ nodeStart p < 64 ∧ streams p ≤ 56 ∧
      (slots p = 256 ∨ slots p = 512) := by rcases hp with rfl|rfl <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs b hb
    unfold liveSlot
    rw [ite_eq_left (by omega : (8*s+b)%8 < 6)]
    omega
  · intro u hu
    unfold liveSlot slot
    split <;> omega
  · intro t ht l hl
    rcases bound.2.2.2 with e|e <;> rw [e] <;> omega
  · intro e he l hl
    dsimp only
    rcases bound.2.2.2 with h|h <;> rw [h] <;> omega

end MldsaGkr.Bridge.Sets
