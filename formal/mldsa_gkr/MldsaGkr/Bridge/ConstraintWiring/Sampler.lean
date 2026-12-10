import MldsaGkr.Bridge.BallChoices.Bytes
import MldsaGkr.Bridge.ConstraintWiring.Records

namespace MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Rows Records MatrixBinding MatrixRows SignatureHash

variable {p : Nat} {g : Stack (2^p)} {i : Fin (2^p)}

private theorem wire_eq (c : Nat → Bool) (a n : Nat) (xs : List Bool) (len : xs.length = n)
    (eq : ∀ b < n, c (a+b) = xs[b]!) : wires c a n = xs := by
  apply List.ext_getElem
  · simp [wires, len]
  · intro b hb hx
    simpa [wires, getElem!_pos xs b hx] using eq b (by lia)

private theorem seed_eq (c : Nat → Bool) (a n : Nat) (eq : ∀ b < n, c (a+b) = false) :
    wires c a n = bits 0 n := by
  apply wire_eq _ _ _ _ (by simp [bits])
  intro b hb
  simpa [bits, getElem!_pos, hb] using eq b hb

private theorem xa_col (r j u) : xaCol g i r j u = rowCol g i .xa (512*stream r j+u) := by
  funext b
  simp [xaCol, rowCol, column, columnOffset, Table.base, Table.height, Nat.add_assoc]

private theorem xa_width (c : Nat → Bool) : (out c "nxt").length = 9 := by cbv

private theorem matrix_rows (xa : ∀ r < 8192, RowAt g i .xa r)
    (matrixCandidate : Equations g i .matrixCandidate) (matrixCounter : Equations g i .matrixCounter) (r j : Fin 4) :
    RowWiring g i r j := by
  let s := stream r j
  have hs : s < 16 := by dsimp [s, stream]; lia
  constructor
  · intro u hu
    dsimp only
    rw [xa_col]
    exact accepts_of_pointwise _ _ (xa _ (by change 512*s+u < 8192; lia))
  · intro u hu b hb
    dsimp only
    rw [xa_col]
    have hm : (512*s+u)%512 = u := by lia
    have hd : (512*s+u)/512 = s := by lia
    let q := 24*(u%56)+b
    have eq := matrixCandidate (512*s+u) b ⟨by lia, by lia, hb⟩
    have hq : q%64 < 64 := Nat.mod_lt _ (by decide)
    have slice (w : Nat) : plane g i (64*w+q%64) = (localWord g i w).getLsbD (q%64) := by
      simp only [plane, show (64*w+q%64)/64 = w by lia, show (64*w+q%64)%64 = q%64 by lia]
    simpa only [Family.pins, hm, hd, WireSource.read, slice, xs, iw, term, s, q, rowCol, column] using eq
  · rw [xa_col]
    apply seed_eq
    intro b hb
    have eq := matrixCounter (512*s) b ⟨by lia, hb⟩
    simpa [Family.pins, WireSource.read, rowCol, column, s] using eq
  · intro u hu
    rw [xa_col, xa_col]
    apply wire_eq
    · exact xa_width _
    · intro b hb
      let v := 512*s+(u+1)
      have hn : v%512 ≠ 0 := by dsimp [v]; lia
      have prev : v-1 = 512*s+u := by simp [v]
      have eq := matrixCounter v b ⟨by dsimp [v]; lia, hb⟩
      simpa only [Family.pins, hn, ↓reduceIte, prev, WireSource.read, rowCol, column, template,
        Table.primary, out, s, v] using eq

private theorem sc_col (u) : BallChoices.scCol (wordView g) i u = rowCol g i .sc u := by
  funext b
  exact raw_plane _ _ (by lia)

private theorem sc_rows (sc : ∀ r < 512, RowAt g i .sc r) (challengeCounter : Equations g i .challengeCounter) :
    BallChoices.RowWiring (wordView g) i := by
  constructor
  · intro u hu
    dsimp only
    rw [sc_col]
    exact accepts_of_pointwise _ _ (sc u hu)
  · rw [sc_col]
    apply seed_eq
    intro b hb
    exact challengeCounter 0 b ⟨by decide,hb⟩
  · intro u hu
    rw [sc_col, sc_col]
    apply wire_eq
    · rfl
    · intro b hb
      exact challengeCounter (u+1) b ⟨by lia,hb⟩

private theorem byte_rows (challengeByte : Equations g i .challengeByte) (signBit : Equations g i .signBit) :
    BallChoices.ByteWiring (wordView g) i := by
  constructor
  · intro u hu b hb
    rw [sc_col]
    have eq := challengeByte u b ⟨hu,hb⟩
    by_cases lo : u < 128
    · have hl : (8+u)/8 < 25 := by lia
      simp only [Family.pins, lo, ↓reduceIte, WireSource.read] at eq
      rw [word_plane _ _ (by lia)] at eq
      rw [ite_eq_left lo, getElem!_pos (stateAt (wordView g) i 79 0) _ hl]
      simp only [stateAt, Permutation.committedState, Vector.getElem_ofFn, Fin.val_zero,
        Nat.mul_zero, Nat.zero_add, rowCol, column, iw, word] at eq ⊢
      exact eq
    · have hl : (u-128)/8 < 25 := by lia
      simpa [Family.pins, lo, WireSource.read, word_plane _ _ (by lia : 8*((u-128)%8)+b < 64),
        rowCol, column, terminal, getElem!_pos, hl, term, iw] using eq
  · intro t ht
    have eq := signBit t 0 ⟨ht,rfl⟩
    change plane g i (columnOffset .sj t 8) = plane g i (64*iw 79 0+t) at eq
    rw [word_plane (iw 79 0) t (by lia)] at eq
    rw [getElem!_pos (stateAt (wordView g) i 79 0) 0 (by decide)]
    unfold BallChoices.sjCol
    rw [raw_plane _ _ (by decide)]
    simpa [columnOffset, Table.base, Table.height, stateAt, Permutation.committedState,
      word, iw] using eq

private theorem sb_col (t k) :
    BallCells.col g i t k = rowCol g i .sb (256*t.val+k.val) := by
  funext b
  simp [BallCells.col, BallCells.sj, rowCol, column, columnOffset, Table.base, Table.height,
    show (256*t.val+k.val)/256 = t.val by lia, Nat.add_assoc]
  split <;> rfl

private theorem sb_pub (t k) :
    BallCells.pub t k = publicBit .sb (256*t.val+k.val) := by
  funext b
  simp [BallCells.pub, publicBit, show (256*t.val+k.val)/256 = t.val by lia,
    show (256*t.val+k.val)%256 = k.val by lia]

private theorem sb_rows (sb : ∀ r < 40*256, RowAt g i .sb r) (challengeRecurrence : Equations g i .challengeRecurrence) :
    BallCells.SBRows g i := by
  constructor
  · intro t k
    dsimp only
    rw [sb_col, sb_pub]
    exact accepts_of_pointwise _ _ (sb _ (by lia))
  · intro k
    apply Prod.ext
    all_goals
      unfold BallCells.current
      rw [sb_col]
    · simpa only [Family.pins, k.isLt, ↓reduceIte, WireSource.read, rowCol, column, Fin.val_zero, Nat.mul_zero, Nat.zero_add] using challengeRecurrence k.val 0 ⟨by lia,by decide⟩
    · simpa only [Family.pins, k.isLt, ↓reduceIte, WireSource.read, rowCol, column, Fin.val_zero, Nat.mul_zero, Nat.zero_add] using challengeRecurrence k.val 1 ⟨by lia,by decide⟩
  · intro t k
    unfold BallCells.current BallCells.nextCell
    rw [sb_col, sb_col, sb_pub]
    let r := 256*t.succ.val+k.val
    have hn : ¬ r < 256 := by dsimp [r]; lia
    have prev : r-256 = 256*t.castSucc.val+k.val := by dsimp [r]; lia
    apply Prod.ext
    · have eq := challengeRecurrence r 0 ⟨by dsimp [r]; lia,by decide⟩
      simpa only [Family.pins, hn, ↓reduceIte, prev, WireSource.read, template, Table.primary,
        rowCol, column, r] using eq
    · have other := challengeRecurrence r 1 ⟨by dsimp [r]; lia,by decide⟩
      simpa only [Family.pins, hn, ↓reduceIte, prev, WireSource.read, template, Table.primary,
        rowCol, column, r] using other

theorem sampler_rows (xa : ∀ r < 8192, RowAt g i .xa r)
    (sc : ∀ r < 512, RowAt g i .sc r) (sb : ∀ r < 40*256, RowAt g i .sb r)
    (matrixCandidate : Equations g i .matrixCandidate) (matrixCounter : Equations g i .matrixCounter) (challengeByte : Equations g i .challengeByte)
    (challengeCounter : Equations g i .challengeCounter) (signBit : Equations g i .signBit) (challengeRecurrence : Equations g i .challengeRecurrence) :
    (∀ r j, MatrixRows.RowWiring g i r j) ∧ BallChoices.RowWiring (wordView g) i ∧
    BallChoices.ByteWiring (wordView g) i ∧ BallCells.SBRows g i :=
  ⟨matrix_rows xa matrixCandidate matrixCounter, sc_rows sc challengeCounter, byte_rows challengeByte signBit, sb_rows sb challengeRecurrence⟩

end MldsaGkr.Bridge.ConstraintWiring
