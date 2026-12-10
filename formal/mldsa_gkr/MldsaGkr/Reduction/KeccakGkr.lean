import MldsaGkr.Reduction.KeccakGkr.Words
import MldsaGkr.Reduction.LinearConsistency.Layout
import MldsaGkr.Header

namespace MldsaGkr.Reduction.KeccakGkr
open MldsaGkr.Bridge
open StatementTree (Count Digest)
open PhysicalKeccak (readWord headSlot)
open MldsaGkr.Reduction.LinearConsistency (slot)

open MldsaGkr (HeaderShape)

variable (n : HeaderShape) (g : Records.Stack n.size)

def nativeBlock (i : Fin n.size) (t l : ℕ) :=
  Native.block (· ^^^ ·) n.val n.depth i.val t l (readWord n g) Nat.toUInt64

private theorem header_tag :
    (n.val + n.depth * 2^32).toUInt64 = ((2^32 * n.depth) ||| n.val).toUInt64 := by
  simpa only [MldsaGkr.Hdr,Nat.mul_comm (2^32),Nat.or_comm (n.depth * 2^32)] using n.header


private theorem matrix_tag (t : ℕ) (ht : t < 128) :
    ((t/8)%4 + (t/32)*256 + 31*65536).toUInt64 = SamplerStreams.matrixTag (t/8) := by
  exact (by decide : ∀ s : Fin 128,
    ((s.val/8)%4 + (s.val/32)*256 + 31*65536).toUInt64 =
      SamplerStreams.matrixTag (s.val/8)) ⟨t,ht⟩

private theorem term_lane (i : Fin n.size) (e l : ℕ) (hl : l < 25) :
    (SignatureHash.terminal (PhysicalKeccak.stack n g) (PhysicalKeccak.pos n i) e)[l]! =
      readWord n g i.val (ConstraintWiring.term e l) := by
  rw [getElem!_pos (SignatureHash.terminal _ _ _) l hl]
  simp only [SignatureHash.terminal, Vector.getElem_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The two transcriptions of the block builder agree for arbitrary stack words. -/
theorem nativeBlock_eq (i : Fin n.size) (t l : ℕ) (ht : t < 128) (hl : l < 25) :
    nativeBlock n g i t l = PhysicalKeccak.block n g i t l := by
  have tag := matrix_tag t ht
  have literal := header_tag n
  have raw (a w : ℕ) : SignatureHash.rawWord (PhysicalKeccak.stack n g) (PhysicalKeccak.pos n i)
      a w = readWord n g i.val (a/64+w) := rfl
  simp only [nativeBlock, Native.block, PhysicalKeccak.block, PhysicalKeccak.group,
    SamplerStreams.headLane, SignatureHash.trBlock, SignatureHash.muBlock,
    SignatureHash.challengeBlock, StatementLeaf.block, StatementHeap.blockWord,
    StatementHeap.headerWord, StatementHeap.nodeWord, PhysicalKeccak.child, raw,
    Records.Field.base, tag, literal, n.pow_depth]
  by_cases hk : t%8 < 6
  · simp only [hk, ↓reduceIte]
    split_ifs <;> first | rfl | lia
  · simp only [hk, ↓reduceIte]
    by_cases h31 : 2*(t/8) + t%8 - 6 = 31
    · by_cases hi : i.val = 0 <;> interval_cases l <;>
        simp (config := {decide := true}) [h31, hi, PhysicalKeccak.tw, ConstraintWiring.term, ConstraintWiring.iw]
    · obtain ⟨b,hb,e⟩ : ∃ b : ℕ, b < 31 ∧ 2*(t/8) + t%8 - 6 = b := ⟨_,by lia,rfl⟩
      interval_cases b
      all_goals
        simp (config := {decide := true}) only [e, Nat.reduceMul, Nat.reduceSub,
          Nat.zero_add, false_and, true_and, and_true, ↓reduceIte]
      all_goals
        split_ifs <;> first
          | rfl
          | lia
          | solve | rw [term_lane _ _ _ _ _ (by lia)]
          | rewrite [Nat.add_sub_assoc (by lia)]; rfl

/-- The direct and template loops use the same output taps at all 128 slots. -/
theorem nativeOutput_eq (i : Fin n.size) (t l : ℕ) (ht : t < 128) (hl : l < 25) :
    Native.output (· ^^^ ·) n.val n.depth i.val t l (readWord n g) Nat.toUInt64 =
      PhysicalKeccak.wired n g i t l := by
  by_cases hk : t%8 < 6
  · simp [Native.output,PhysicalKeccak.wired,hk,ConstraintWiring.iw,ConstraintWiring.term,
      PhysicalKeccak.iw,PhysicalKeccak.tw]
  · obtain ⟨b,hb,e⟩ : ∃ b : ℕ, b < 32 ∧ 2*(t/8)+t%8-6 = b := ⟨_,by lia,rfl⟩
    have hb' (v : ℕ) (hv : v < 32) : SignatureHash.slot v < 128 := by unfold SignatureHash.slot; lia
    have hblock (z : ℕ) (hz : z < 32) :
        Native.block (· ^^^ ·) n.val n.depth i.val (SignatureHash.slot z) l (readWord n g) Nat.toUInt64 =
          PhysicalKeccak.block n g i (SignatureHash.slot z) l := nativeBlock_eq n g i _ l (hb' z hz) hl
    interval_cases b <;>
      simp (config := {decide := true}) (disch := decide) [Native.output,PhysicalKeccak.wired,PhysicalKeccak.group,
        hk,e,ConstraintWiring.iw,ConstraintWiring.term,PhysicalKeccak.iw,PhysicalKeccak.tw,Records.Field.base,
        hblock,List.lookup]
    split_ifs <;> rfl

/-- The Rust head list consists of 16 matrix heads followed by six selected sponge heads. -/
def heads := (List.range 16).map (8*·) ++ [0,10,11,18,20,31].map SignatureHash.slot

theorem head_at : ∀ h : Fin 22, heads.getD h.val 0 = headSlot h := by decide

/-- template_words builds local taps at position zero, relocates them to i, and
    emits the leaf index and the whole tree/header block separately at i. -/
def templateBlock (i : Fin n.size) (t l : ℕ) :=
  if t = SignatureHash.slot 31 ∨ (t = SignatureHash.slot 20 ∧ l = 1) then nativeBlock n g i t l
  else Native.block (· ^^^ ·) n.val n.depth 0 t l (fun _ => readWord n g i.val) Nat.toUInt64

private theorem localBlock (i : Fin n.size) (t l : ℕ)
    (tree : t ≠ SignatureHash.slot 31) (tag : ¬(t = SignatureHash.slot 20 ∧ l = 1)) :
    Native.block (· ^^^ ·) n.val n.depth 0 t l (fun _ => readWord n g i.val) Nat.toUInt64 =
      nativeBlock n g i t l := by
  by_cases hk : t%8 < 6
  · simp [nativeBlock,Native.block,hk]
  · let b := 2*(t/8)+t%8-6
    have e31 : b ≠ 31 := by unfold b; simp [SignatureHash.slot] at tree; lia
    have e20 : ¬(b = 20 ∧ l = 1) := by unfold b; simp [SignatureHash.slot] at tag; lia
    by_cases leaf : 20 ≤ b ∧ b ≤ 30
    · have off : 17*(b-20)+l ≠ 1 := by lia
      simp [nativeBlock,Native.block,hk,← show b = 2*(t/8)+t%8-6 from rfl,leaf,off]
    · simp [nativeBlock,Native.block,hk,← show b = 2*(t/8)+t%8-6 from rfl,leaf,e31]

theorem templateBlock_eq (i : Fin n.size) (t l : ℕ) :
    templateBlock n g i t l = nativeBlock n g i t l := by
  unfold templateBlock
  split_ifs with h
  · rfl
  · exact localBlock n g i t l (fun he => h (Or.inl he)) (fun he => h (Or.inr he))

private def atSize : Fin (2^n.depth) → Fin n.size := Fin.cast n.pow_depth

def headWord (rhs : Bool) (i : Fin (2^n.depth)) (j : Fin 1024) : UInt64 :=
  let t := heads.getD (j.val/32) 0
  let l := j.val%32
  if rhs then templateBlock n g (atSize n i) t l else readWord n g i.val (ConstraintWiring.iw t l)

def digestWord (rhs : Bool) (D : Digest) (j : Fin 4) : UInt64 :=
  if rhs then StatementHeap.packLE (fun k => D[8*j.val+k]!) else readWord n g 0 (ConstraintWiring.term 21 j.val)

/-- The active rows in the two Keccak wiring slots before their fresh location weights. -/
def wiringHolds (D : Digest) (s : Fin 19) : Prop :=
  match slot s with
  | .permutationHead => ∀ (i : Fin (2^n.depth)) (j : Fin 1024), j.val/32 < 22 → j.val%32 < 25 → headWord n g false i j = headWord n g true i j
  | .digestLane => ∀ j, digestWord n g false D j = digestWord n g true D j
  | _ => True

theorem keccak_wiring_iff (D : Digest) :
    (wiringHolds n g D 17 ↔ ∀ (i : Fin n.size) (h : Fin 22) (l : Fin 25),
      readWord n g i.val (PhysicalKeccak.iw (headSlot h) l.val) = PhysicalKeccak.block n g i (headSlot h) l.val) ∧
    (wiringHolds n g D 18 ↔ ∀ j : Fin 4, readWord n g 0 (PhysicalKeccak.tw 21 j.val) =
      StatementHeap.packLE (fun k => D[8*j.val+k]!)) := by
  have ht : ∀ h : Fin 22, headSlot h < 128 := by decide
  simp only [wiringHolds, show LinearConsistency.slot 17 = .permutationHead by decide, show LinearConsistency.slot 18 = .digestLane by decide,
    headWord, digestWord,Bool.false_eq_true, ↓reduceIte]
  constructor
  · constructor
    · intro h i j l
      let k : Fin 1024 := ⟨l.val + 32*j.val, by have := j.isLt; have := l.isLt; lia⟩
      have hj : k.val/32 = j.val := by dsimp [k]; have := l.isLt; lia
      have hl : k.val%32 = l.val := by dsimp [k]; have := l.isLt; lia
      have eq := h (i.cast n.pow_depth.symm) k (hj ▸ j.isLt) (hl ▸ l.isLt)
      rw [hl,hj,head_at j,templateBlock_eq _ _ _ _ _,nativeBlock_eq _ _ _ _ _ (ht j) l.isLt] at eq
      exact eq
    · intro h i k hj hl
      let j : Fin 22 := ⟨k.val/32,hj⟩
      let l : Fin 25 := ⟨k.val%32,hl⟩
      rw [head_at j,templateBlock_eq _ _ _ _ _,nativeBlock_eq _ _ _ _ _ (ht j) hl]
      exact h (atSize n i) j l
  · rfl

end MldsaGkr.Reduction.KeccakGkr
