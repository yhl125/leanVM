module

public import MLDSA.Spec.Sampling

@[expose] public section
namespace MldsaGkr.Bridge.BallPrefix
open MLDSA.Spec

def prefixBytes (s : ShakeStream) : Nat → List UInt8
  | 0 => []
  | count + 1 => s.next.1 :: prefixBytes s.next.2 count

def advance (s : ShakeStream) : Nat → ShakeStream
  | 0 => s
  | count + 1 => advance s.next.2 count

theorem squeeze_parts (s : ShakeStream) (k : Nat) :
    (s.squeeze k).1.data.toList = prefixBytes s k ∧ (s.squeeze k).2 = advance s k := by
  let step := fun (v : ShakeStream × Bytes) (_ : Nat) => (v.1.next.2, v.2.push v.1.next.1)
  have loop (xs : List Nat) (st : ShakeStream) (acc : Bytes) :
      let pair := xs.foldl step (st, acc)
      pair.2.data.toList = acc.data.toList ++ prefixBytes st xs.length ∧
        pair.1 = advance st xs.length := by
    induction xs generalizing st acc with
    | nil => simp [prefixBytes, advance]
    | cons x xs ih =>
      simpa [step, ByteArray.push, prefixBytes, advance] using ih st.next.2 (acc.push st.next.1)
  simpa [ShakeStream.squeeze, List.forIn_pure_yield_eq_foldl, List.range_eq_range', step]
    using loop (List.range k) s ByteArray.empty

private theorem advance_add (s : ShakeStream) (a b : Nat) :
    advance s (a+b) = advance (advance s a) b := by
  induction a generalizing s with
  | zero => simp [advance]
  | succ a ih => simpa [Nat.succ_add, advance] using ih s.next.2

@[simp] theorem length_prefixBytes (s : ShakeStream) (count : Nat) :
    (prefixBytes s count).length = count := by
  induction count generalizing s <;> simp [prefixBytes, *]

private theorem drop_prefixBytes (s : ShakeStream) (count used : Nat) (h : used ≤ count) :
    (prefixBytes s count).drop used = prefixBytes (advance s used) (count - used) := by
  induction used generalizing s count with
  | zero => simp [advance]
  | succ used ih =>
    cases count with
    | zero => lia
    | succ count => simpa [prefixBytes, advance] using ih s.next.2 count (by lia)

def firstOffset (bytes : List UInt8) (i : Nat) : Nat :=
  bytes.findIdx fun b => b.toNat ≤ i

/-- The offset is zero-based. A hit consumes the rejected bytes and the hit itself. -/
theorem sampleIndex_prefix (s : ShakeStream) (count i : Nat)
    (hit : firstOffset (prefixBytes s count) i < count) :
    let bytes := prefixBytes s count
    let k := firstOffset bytes i
    sampleIndex s i = (bytes[k]!.toNat, advance s (k + 1)) := by
  dsimp only
  induction count generalizing s with
  | zero => lia
  | succ count ih =>
    rw [sampleIndex.eq_1]
    by_cases eligible : s.next.1.toNat ≤ i
    · simp [prefixBytes, firstOffset, List.findIdx_cons, eligible, advance]
    · simp only [prefixBytes, firstOffset, List.findIdx_cons, decide_eq_false eligible,
        Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_right] at hit
      simpa [prefixBytes, firstOffset, List.findIdx_cons, eligible, advance] using ih s.next.2 hit

structure State where
  cursor : Nat       -- index bytes consumed, excluding the eight sign bytes
  remaining : List UInt8
  coeffs : IntPoly

def signedSwap (c : IntPoly) (i j : Nat) (sign : Int) : IntPoly :=
  (c.set! i c[j]!).set! j sign

theorem signedSwap_cell (c : IntPoly) (i j : Nat) (sign : Int) (k : Fin n) :
    (signedSwap c i j sign)[k.val] =
      if j = k.val then sign else if i = k.val then c[j]! else c[k.val] := by
  simp only [signedSwap, Vector.getElem_set! k.isLt]

def signAt (bits : Message) (i : Nat) : Int :=
  if bits[i+τ-n]! then -1 else 1

def place (bits : Message) (st : State) (i : Nat) : Option State :=
  let k := firstOffset st.remaining i
  if k < st.remaining.length then
    some ⟨st.cursor + (k+1), st.remaining.drop (k+1),
      signedSwap st.coeffs i st.remaining[k]!.toNat (signAt bits i)⟩
  else none

/-- State after a requested number of placements, or exhaustion before that row. -/
def traceAt (bits : Message) (bytes : List UInt8) (placements : Fin 40) : Option State :=
  (List.range' 217 placements).foldlM (place bits) ⟨0, bytes, Vector.replicate n 0⟩

theorem traceAt_zero (bits : Message) (bytes : List UInt8) :
    traceAt bits bytes 0 = some ⟨0, bytes, Vector.replicate n 0⟩ := rfl

theorem traceAt_succ (bits : Message) (bytes : List UInt8) (t : Fin 39) :
    traceAt bits bytes t.succ = (traceAt bits bytes t.castSucc).bind (fun st => place bits st (217+t)) := by
  simp [traceAt, List.range'_1_concat]

def signHead (ctilde : Bytes) : Bytes × ShakeStream :=
  (shakeInit 136 (BytesToBits ctilde)).squeeze 8

def ballPrefix (ctilde : Bytes) : Option State :=
  let (signs, s) := signHead ctilde
  traceAt (BytesToBits signs) (prefixBytes s 264) 39

def f1Step (bits : Message) (st : ShakeStream × IntPoly) (i : Nat) :
    ShakeStream × IntPoly :=
  let (j, s) := sampleIndex st.1 i
  (s, signedSwap st.2 i j (signAt bits i))

private theorem scan_agrees (bits : Message) (rows : List Nat) (s : ShakeStream)
    (count cursor : Nat) (c : IntPoly) (out : State) (start : ShakeStream)
    (atCursor : s = advance start cursor)
    (done : rows.foldlM (place bits) ⟨cursor, prefixBytes s count, c⟩ = some out) :
    rows.foldl (f1Step bits) (s, c) = (advance start out.cursor, out.coeffs) := by
  induction rows generalizing s count cursor c with
  | nil =>
    change some _ = some out at done
    cases done
    simp [atCursor]
  | cons i rows ih =>
    let k := firstOffset (prefixBytes s count) i
    by_cases hit : firstOffset (prefixBytes s count) i < count
    · have step := sampleIndex_prefix s count i hit
      simp only [List.foldlM_cons, place, length_prefixBytes, hit, ↓reduceIte, bind, Option.bind] at done
      rw [drop_prefixBytes s count (k+1) (Nat.succ_le_of_lt hit)] at done
      have next := ih _ _ _ _ (by rw [advance_add start cursor, ← atCursor]) done
      simpa only [List.foldl_cons, f1Step, step] using next
    · simp [List.foldlM_cons, place, hit] at done

/-- Every completed row identifies both the ML-DSA specification stream position and the integer vector. -/
theorem traceAt_agrees (bits : Message) (s : ShakeStream) (count : Nat) (t : Fin 40) (out : State)
    (done : traceAt bits (prefixBytes s count) t = some out) :
    (List.range' 217 t).foldl (f1Step bits) (s, Vector.replicate n 0) =
      (advance s out.cursor, out.coeffs) :=
  scan_agrees bits _ s count 0 _ out s rfl done

theorem sampleInBall_prefix (ctilde : Bytes) (_hlen : ctilde.size = 32) (out : State)
    (complete : ballPrefix ctilde = some out) :
    SampleInBall ctilde = out.coeffs := by
  have loop := traceAt_agrees (BytesToBits (signHead ctilde).1) (signHead ctilde).2 264 39 out complete
  unfold SampleInBall
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  exact congrArg Prod.snd loop

end MldsaGkr.Bridge.BallPrefix
