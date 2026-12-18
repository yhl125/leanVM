import MldsaGkr.Bridge.PhysicalKeccak.Schedule

namespace MldsaGkr.Bridge.PhysicalKeccak
open StatementTree MLDSA.Spec MldsaGkr.PermutationSpec.Protocol.KeccakGkr
open SignatureHash (slot stateAt outAt terminal)

attribute [local irreducible] roundsFrom

variable {n : Shape} {g : Records.Stack n.size} {D : Digest}
variable (eqs : Equations n g D) (i : Fin n.size)

private theorem slot_bound (b : Nat) (hb : b < 32) : slot b < 128 := by unfold slot; lia
private theorem slot_group (b : Nat) : group (slot b) = b := by unfold group slot; lia
private theorem slot_extra (b : Nat) : ¬ slot b % 8 < 6 := by unfold slot; lia

private theorem input_lane (t : Nat) (ht : t < 128) (l : Fin 25) :
    (state n g i t 0)[l.val] = readWord n g i.val (iw t l.val) := by
  simp only [state, stateAt, Permutation.committedState, Vector.getElem_ofFn,
    Nat.mod_eq_of_lt ht, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
  rfl

private theorem terminal_lane (e : Nat) (l : Fin 25) :
    (terminal (stack n g) (pos n i) e)[l.val] = readWord n g i.val (tw e l.val) := by
  simp only [terminal, Vector.getElem_ofFn]; rfl

include eqs in
private theorem mid (t : Nat) (ht : t < 128) :
    state n g i t 1 = roundsFrom 0 12 (state n g i t 0) :=
  Vector.ext fun l hl => eqs.first i ⟨t,ht⟩ ⟨l,hl⟩

include eqs in
private theorem result (t : Nat) (ht : t < 128) (l : Fin 25) :
    (outAt (stack n g) (pos n i) t)[l.val] = wired n g i t l.val :=
  eqs.second i ⟨t,ht⟩ l

include eqs in
private theorem head (h : Fin 22) (t : Nat) (he : headSlot h = t) (ht : t < 128) (l : Fin 25) :
    (state n g i t 0)[l.val] = block n g i t l.val := by
  rw [input_lane i t ht]
  simpa only [he] using eqs.permutationHead i h l

include eqs in
/-- Project a consecutive absorb chain, using the physical selector at each source slot. -/
private theorem absorb (start count : Nat) (h : Fin 22)
    (blk : Nat → Nat → UInt64) (last : KeccakState)
    (headEq : headSlot h = slot start) (positive : 0 < count) (bound : start+count ≤ 32)
    (blocks : ∀ b < count, ∀ l, block n g i (slot (start+b)) l = blk b l)
    (next : ∀ b, b+1 < count → ∀ l, wired n g i (slot (start+b)) l =
      readWord n g i.val (iw (slot (start+(b+1))) l) ^^^ block n g i (slot (start+(b+1))) l)
    (endEq : ∀ l : Fin 25, wired n g i (slot (start+(count-1))) l.val = last[l.val]) :
    SignatureHash.Chain (stack n g) (pos n i) start count blk last := by
  constructor
  · intro b hb
    exact mid eqs i _ (slot_bound _ (by lia))
  · intro l
    exact (head eqs i h _ headEq (slot_bound _ (by lia)) l).trans (blocks 0 positive l.val)
  · intro b hb l
    rw [result eqs i _ (slot_bound _ (by lia)) l, next b hb,
      ← input_lane i _ (slot_bound _ (by lia)) l, blocks (b+1) hb]
  · apply Vector.ext
    intro l hl
    exact (result eqs i _ (slot_bound _ (by lia)) ⟨l,hl⟩).trans (endEq ⟨l,hl⟩)

local macro "group_cases" : tactic => `(tactic|
  (intro b hb l; interval_cases b <;> rfl))
local macro "absorb_next" : tactic => `(tactic|
  (intro b hb l
   simp only [wired, slot_extra, slot_group, ite_false, Nat.add_assoc]
   split_ifs <;> first | lia | rfl))
local macro "term_tac" : tactic => `(tactic|
  (intro l; rw [terminal_lane]; rfl))

include eqs in
theorem signature_wiring :
    SignatureHash.TrWiring (stack n g) (pos n i) ∧
    SignatureHash.MuWiring (stack n g) (pos n i) ∧
    SignatureHash.ChallengeWiring (stack n g) (pos n i) := by
  refine ⟨?_, ?_, ?_⟩
  · apply absorb eqs i 0 10 16 _ _ rfl (by decide) (by decide)
    · group_cases
    · absorb_next
    · term_tac
  · apply absorb eqs i 10 1 17 _ _ rfl (by decide) (by decide)
    · group_cases
    · intro b hb; lia
    · term_tac
  · apply absorb eqs i 11 7 18 _ _ rfl (by decide) (by decide)
    · group_cases
    · absorb_next
    · intro l
      simp only [SignatureHash.challengeTerminal, Vector.getElem_ofFn, terminal_lane]
      change readWord n g i.val (if l.val < 4 then _ else _) = _
      split <;> rfl

include eqs in
theorem sampler_wiring :
    (∀ r j : Fin 4, SamplerStreams.MatrixWiring (stack n g) (pos n i) r j) ∧
    SamplerStreams.BallWiring (stack n g) (pos n i) := by
  constructor
  · intro r j
    let s := 4*r.val+j.val
    have hs : s < 16 := by dsimp [s]; lia
    change SamplerStreams.Wiring _ _ (8*s) 6 s _
    constructor
    · intro l
      rw [head eqs i ⟨s, by lia⟩ _ (by simp [headSlot, hs]) (by lia)]
      simp [block, ← show 4*r.val+j.val = s from rfl]
    · intro b hb; exact mid eqs i _ (by lia)
    · intro b hb
      apply Vector.ext
      intro l hl
      rw [result eqs i _ (by lia) ⟨l,hl⟩, input_lane i _ (by lia) ⟨l,hl⟩]
      simp only [wired, ite_eq_left (by lia : (8*s+b)%8 < 6),
        ite_eq_left (by lia : (8*s+b)%8 < 5), Nat.add_assoc]
    · apply Vector.ext
      intro l hl
      rw [result eqs i _ (by lia) ⟨l,hl⟩, terminal_lane i s ⟨l,hl⟩]
      simp (disch := lia) [wired, show (8*s+(6-1))/8 = s by lia]
  · constructor
    · intro l
      exact head eqs i 19 78 rfl (by decide) l
    · intro b hb; exact mid eqs i _ (by lia)
    · intro b hb
      have : b = 0 := by lia
      subst b
      apply Vector.ext
      intro l hl
      exact (result eqs i 78 (by decide) ⟨l,hl⟩).trans (input_lane i 79 (by decide) ⟨l,hl⟩).symm
    · apply Vector.ext
      intro l hl
      exact (result eqs i 79 (by decide) ⟨l,hl⟩).trans (terminal_lane i 19 ⟨l,hl⟩).symm

private theorem heap_word (a e l : Nat) (ha : a < n.size) (hl : l < 25) :
    (StatementHeap.termState n g a e)[l]! = readWord n g a (tw e l) := by
  rw [getElem!_pos (StatementHeap.termState n g a e) l hl]
  simp only [StatementHeap.termState, terminal, Vector.getElem_ofFn, SignatureHash.word,
    StatementHeap.position_on_heap n a ha]
  rfl

private theorem child_word (c l : Nat) (hc : c < n.size+n.size) (hl : l < 25) :
    child n g c l = StatementHeap.childWords n g c l := by
  unfold child StatementHeap.childWords
  by_cases h : c < n.size
  · simp [h, Nat.mod_eq_of_lt h, heap_word c 21 l h hl]
  · have rem : c % n.size = c-n.size := by
      rw [Nat.mod_eq_sub_mod (by lia : n.size ≤ c), Nat.mod_eq_of_lt (by lia)]
    simp [h, rem, heap_word (g := g) (c-n.size) 20 l (by lia) hl]

private theorem heap_head (l : Fin 25) :
    block n g i (slot 31) l.val = StatementHeap.headWord n g i.val l.val := by
  change (if i.val = 0 then _ else _) = _
  unfold StatementHeap.headWord
  split
  · have one : 1 < n.size := by unfold Shape.size; lia
    simp only [StatementHeap.blockWord, StatementHeap.headerWord]
    split_ifs <;> first | rfl | rw [heap_word 1 21 _ one (by lia)]
  · simp only [StatementHeap.blockWord, StatementHeap.nodeWord]
    split_ifs <;> first | rfl | apply child_word <;> lia

private theorem segment_eq (half : Fin 2) :
    StatementHeap.segment n g i.val half = state n g i (slot 31) half := by
  unfold StatementHeap.segment state stateAt
  congr 1
  apply Fin.ext
  exact StatementHeap.position_on_heap n i.val i.isLt

include eqs in
theorem statement_wiring :
    (∀ i : Fin n.size, StatementLeaf.LeafWiring n (stack n g) i) ∧
    StatementHeap.Wiring n g (fun i => output n g i (slot 31)) ∧ StatementHeap.DigestLane n g D := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    apply absorb eqs j 20 11 20 _ _ rfl (by decide) (by decide)
    · group_cases
    · absorb_next
    · term_tac
  · constructor
    · intro j l
      rw [segment_eq j]
      exact (head eqs j 21 _ rfl (by decide) l).trans (heap_head j l)
    · intro j
      rw [segment_eq j, segment_eq j]
      exact mid eqs j _ (by decide)
    · intro j
      rw [segment_eq j]
      apply Vector.ext
      intro l hl
      simp only [output, Vector.getElem_ofFn]
      exact (eqs.second j ⟨slot 31, by decide⟩ ⟨l,hl⟩).symm
    · intro j
      apply Vector.ext
      intro l hl
      simp only [output, Vector.getElem_ofFn]
      change readWord n g j.val (tw 21 l) = (StatementHeap.termState n g j.val 21)[l]
      simpa only [getElem!_pos (StatementHeap.termState n g j.val 21) l hl] using
        (heap_word (g := g) j.val 21 l j.isLt hl).symm
  · intro l
    rw [heap_word (g := g) 0 21 l.val (by unfold Shape.size; lia) (by lia)]
    exact eqs.digestLane l

end MldsaGkr.Bridge.PhysicalKeccak
