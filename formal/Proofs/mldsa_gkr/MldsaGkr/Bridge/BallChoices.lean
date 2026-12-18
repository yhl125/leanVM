import MldsaGkr.Bridge.BallChoices.Bytes
import MldsaGkr.Bridge.BallChoices.Product

namespace MldsaGkr.Bridge.BallChoices
open MLDSA.Spec BallPrefix SamplerStreams

variable {p : Nat} {stack : Nat → UInt64} {i : Fin (2^p)}

private theorem count_mono (rows : RowWiring stack i) {a b : Nat} (hab : a ≤ b) (hb : b < 512) :
    countAt stack i a ≤ countAt stack i b := by
  induction b with
  | zero => simp_all
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | lt
    · exact Nat.le_refl _
    · apply (ih (by lia) (by lia)).trans
      rw [show countAt stack i (b+1) = _ from count_step rows b (by lia)]
      exact Nat.le_add_right _ _

private structure AtCursor (stack : Nat → UInt64) (i : Fin (2^p)) (t : Nat) (st : State) : Prop where
  cursor : st.cursor ≤ 264
  remaining : st.remaining = (indexBytes (ctilde stack i)).drop st.cursor
  count : countAt stack i st.cursor = t

private theorem locate (cap : 2^p ≤ 2^24) (rows : RowWiring stack i)
    (readByte : ∀ u < 264, byteAt stack i u = ((indexBytes (ctilde stack i))[u]!).toNat)
    (product : ExactProduct (p := p) stack) (t : Fin 39) (st : State) (atRow : AtCursor stack i t st) :
    let k := firstOffset st.remaining (217+t)
    k < st.remaining.length ∧ byteAt stack i (st.cursor+k) = sjIndex stack i t ∧
      st.remaining[k]!.toNat = sjIndex stack i t ∧ scCol stack i (st.cursor+k) 34 = true ∧
      countAt stack i (st.cursor+(k+1)) = t.val+1 := by
  obtain ⟨u, hu, em, rank, idx⟩ := source_row (i := i) cap product t
  have eff := (sc_ports _ (rows.accept u (by lia)) (reachable rows u (by lia))).1
  change scCol stack i u 34 = eligible (countAt stack i u) (byteAt stack i u) at eff
  have hit : byteAt stack i u ≤ 217+t := by simpa [em, eligible, rank] using eff.symm
  have step := count_step rows u (by lia)
  change countAt stack i (u+1) = countAt stack i u + (eligible _ _).toNat at step
  rw [← eff, em, rank] at step
  have hcursor := atRow.cursor
  have start : st.cursor ≤ u := by
    by_contra! late
    have mono := count_mono rows (show u+1 ≤ st.cursor by lia) (by lia)
    rw [atRow.count, step] at mono
    simp at mono
  let k := u-st.cursor
  have off : st.cursor+k = u := by dsimp [k]; lia
  have len : st.remaining.length = 264-st.cursor := by simp [atRow.remaining, indexBytes]
  have hk : k < st.remaining.length := by lia
  have get (j : Nat) (hj : j < st.remaining.length) :
      st.remaining[j]!.toNat = byteAt stack i (st.cursor+j) := by
    rw [readByte _ (by lia), getElem!_pos _ j hj]
    simp [atRow.remaining, List.getElem_drop, getElem!_pos, indexBytes, show st.cursor+j < 264 by lia]
  have picked : firstOffset st.remaining (217+t) = k := by
    apply (List.findIdx_eq hk).mpr
    constructor
    · have e := get k hk
      rw [off, getElem!_pos st.remaining k hk] at e
      simpa [e] using hit
    · intro j hj
      let v := st.cursor+j
      have hv : v < u := by dsimp [v]; lia
      have lo : countAt stack i st.cursor ≤ countAt stack i v := count_mono rows (Nat.le_add_right st.cursor j) (show v < 512 by lia)
      have hi := count_mono rows (show v ≤ u by lia) (by lia)
      have hi' := count_mono rows (show v+1 ≤ u by lia) (by lia)
      have before : countAt stack i v = t.val := by rw [atRow.count] at lo; lia
      have trans := count_step rows v (by lia)
      change countAt stack i (v+1) = countAt stack i v + (eligible _ _).toNat at trans
      have no : ¬ byteAt stack i v ≤ 217+t := by
        intro yes
        simp [before, eligible, yes] at trans
        lia
      have e := get j (by lia)
      rw [getElem!_pos st.remaining j (by lia)] at e
      simpa [e, v] using no
  dsimp only
  rw [picked]
  exact ⟨hk, off ▸ idx, (get k hk).trans (off ▸ idx), off ▸ em,
    by rw [← Nat.add_assoc, off]; exact step⟩

private theorem state_exists (cap : 2^p ≤ 2^24) (wire : BallWiring stack i)
    (rows : RowWiring stack i) (bytes : ByteWiring stack i) (product : ExactProduct (p := p) stack)
    (t : Fin 40) :
    ∃ st, traceAt (signBits (ctilde stack i)) (indexBytes (ctilde stack i)) t = some st ∧
      AtCursor stack i t st := by
  induction t using Fin.induction with
  | zero => exact ⟨_, traceAt_zero .., by exact ⟨Nat.zero_le _, rfl, count_zero rows⟩⟩
  | succ t ih =>
    obtain ⟨st, trace, atRow⟩ := ih
    obtain ⟨hk, _, _, _, next⟩ := locate cap rows (reader_bytes wire bytes).1 product t st atRow
    rw [traceAt_succ, trace]
    simp only [Option.bind_some, place, hk, ↓reduceIte, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ?_, next⟩
    · have len : st.remaining.length = 264-st.cursor := by simp [atRow.remaining, indexBytes]
      have := atRow.cursor
      dsimp only
      lia
    · simp only [atRow.remaining, List.drop_drop]

theorem challenge_choices (cap : 2^p ≤ 2^24) (wire : BallWiring stack i)
    (rows : RowWiring stack i) (bytes : ByteWiring stack i) (product : ExactProduct (p := p) stack)
    (t : Fin 39) :
    let c := ctilde stack i
    ∃ st, traceAt (signBits c) (indexBytes c) t.castSucc = some st ∧
      st.remaining = (indexBytes c).drop st.cursor ∧
      let k := firstOffset st.remaining (217+t)
      k < st.remaining.length ∧ scCol stack i (st.cursor+k) 34 = true ∧
        sjIndex stack i t = st.remaining[k]!.toNat ∧ sjSign stack i t = signAt (signBits c) (217+t) := by
  obtain ⟨st, trace, atRow⟩ := state_exists cap wire rows bytes product t.castSucc
  obtain ⟨hk, _, eq, em, _⟩ := locate cap rows (reader_bytes wire bytes).1 product t st atRow
  refine ⟨st, trace, atRow.remaining, hk, em, eq.symm, ?_⟩
  simp only [sjSign, signAt, (reader_bytes wire bytes).2 t t.isLt,
    show 217+t.val+τ-n = t.val by change 217+t.val+39-256 = t.val; lia]

theorem challenge_complete (cap : 2^p ≤ 2^24) (wire : BallWiring stack i)
    (rows : RowWiring stack i) (bytes : ByteWiring stack i) (product : ExactProduct (p := p) stack) :
    ∃ st, ballPrefix (ctilde stack i) = some st ∧ st.cursor ≤ 264 ∧
      countAt stack i st.cursor = 39 ∧ (scLeaves stack i).length = 39 := by
  obtain ⟨st, trace, atRow⟩ := state_exists cap wire rows bytes product 39
  have lower := count_mono rows atRow.cursor (by decide : 264 < 512)
  have upper := reachable rows 264 (by decide)
  rw [atRow.count] at lower
  exact ⟨st, trace, atRow.cursor, atRow.count, (scLeaves_length rows).trans (by lia)⟩

end MldsaGkr.Bridge.BallChoices
