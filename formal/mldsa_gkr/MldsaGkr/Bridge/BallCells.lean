import MldsaGkr.Bridge.BallCells.Rows

namespace MldsaGkr.Bridge.BallCells
open Records StageZero BallPrefix MldsaGkr.Lattice MLDSA.Spec MLDSA.Lemmas.ZEncoding

/-- The reachable signed values and their exact (positive, negative) columns. -/
inductive Encodes : Int → Cell → Prop
  | zero : Encodes 0 (false, false)
  | pos : Encodes 1 (true, false)
  | neg : Encodes (-1) (false, true)

variable {P : Nat} {g : Stack P} {p : Fin P}

def signBits (ctilde : Bytes) := BytesToBits (signHead ctilde).1
def indices (ctilde : Bytes) := prefixBytes (signHead ctilde).2 264

/-- per-placement conclusions on the physical SampleIndex columns at this position. -/
def SJInputs (g : Stack P) (p : Fin P) (ctilde : Bytes) : Prop :=
  ∀ t : Fin 39, ∃ st, traceAt (signBits ctilde) (indices ctilde) t.castSucc = some st ∧
    let i := 217+t.val
    let off := firstOffset st.remaining i
    off < st.remaining.length ∧
    (index g p t.castSucc).val = st.remaining[off]!.toNat ∧
    (if sj g p t.castSucc 8 then (-1 : Int) else 1) = signAt (signBits ctilde) i

variable {ctilde : Bytes} {z : IntPolyVec l} {h : Hint}

private theorem trace_cells (rows : SBRows g p) (inputs : SJInputs g p ctilde)
    (t : Fin 40) (out : State)
    (atRow : traceAt (signBits ctilde) (indices ctilde) t = some out) (k : Fin 256) :
    Encodes out.coeffs[k.val] (current g p t k) := by
  induction t using Fin.induction generalizing out k with
  | zero =>
    rw [traceAt_zero] at atRow
    cases atRow
    rw [rows.seed]
    simpa using Encodes.zero
  | succ t ih =>
    obtain ⟨st, before, hit, chosen, sign⟩ := inputs t
    rw [traceAt_succ, before] at atRow
    change place _ st _ = some out at atRow
    simp only [place, hit, ↓reduceIte, Option.some.injEq] at atRow
    subst out
    let j := index g p t.castSucc
    have claim := (row_step rows t j).1 rfl
    rw [rows.copy, (row_step rows t k).2]
    change Encodes (signedSwap st.coeffs _ _ _)[k.val] _
    rw [signedSwap_cell st.coeffs _ _ _ k, ← chosen]
    by_cases sel : j = k
    · simp only [show index g p t.castSucc = k from sel, ↓reduceIte, ← sign]
      cases s : sj g p t.castSucc 8
      · exact Encodes.pos
      · exact Encodes.neg
    · have distinct : (index g p t.castSucc).val ≠ k.val := fun e => sel (Fin.ext e)
      simp only [show index g p t.castSucc ≠ k from sel, distinct, ↓reduceIte]
      by_cases copy : 217+t.val = k.val
      · rw [ite_eq_left copy, ite_eq_left copy, claim]
        rw [getElem!_pos st.coeffs j.val j.isLt]
        exact ih st before j
      · simpa only [ite_eq_right copy] using ih st before k

/-- All forty committed current layers at a decoded RAW_SIG position, including padding. -/
theorem sb_trace (decoded : sigDecode (readField g p .sig) = some (ctilde,z,h))
    (rows : SBRows g p) (inputs : SJInputs g p ((readField g p .sig).extract 0 32))
    (t : Fin 40) (st : State)
    (atRow : traceAt (signBits ctilde) (indices ctilde) t = some st) (k : Fin 256) :
    Encodes st.coeffs[k.val] (current g p t k) := by
  have prefixEq := ((sigDecode_shape _ (raw_lengths g p).2.2 _ _ _).mp decoded).1
  rw [← prefixEq] at inputs
  exact trace_cells rows inputs t st atRow k

def inputBit (cell : Cell) (b : Nat) : Bool :=
  if b = 0 then cell.1 else if 13 ≤ b then cell.2 else false

def ChallengePolynomial (g : Stack P) {p : Fin P} (B : Boundary p) : Prop :=
  ∀ k (b : Fin 23), bfBit B 12 k b = inputBit (current g p 39 k) b

/-- The actual 23-bit BF word, as an integer before reducing modulo q. -/
theorem challenge_word {B : Boundary p} (wire : ChallengePolynomial g B) (k : Fin 256) :
    B.W 12 0 k = (bitValue (inputBit (current g p 39 k)) 23 : Int) := by
  rw [bfWord]
  exact congrArg Nat.cast (bitValue_congr _ fun b hb => wire k ⟨b,hb⟩)

private theorem word_cases {v : Int} {cell : Cell} (e : Encodes v cell) :
    (bitValue (inputBit cell) 23 = 0 ∧ v = 0) ∨
    (bitValue (inputBit cell) 23 = 1 ∧ v = 1) ∨
    (bitValue (inputBit cell) 23 = 8380416 ∧ v = -1) := by
  cases e <;> decide

theorem challenge_input {B : Boundary p}
    (decoded : sigDecode (readField g p .sig) = some (ctilde,z,h))
    (rows : SBRows g p) (inputs : SJInputs g p ((readField g p .sig).extract 0 32))
    (wire : ChallengePolynomial g B) (out : State) (complete : ballPrefix ctilde = some out) :
    inputPoly (B.W 12) = toRq (SampleInBall ctilde) := by
  have prefixEq := ((sigDecode_shape _ (raw_lengths g p).2.2 _ _ _).mp decoded).1
  have size : ctilde.size = 32 := by
    rw [prefixEq, ByteArray.size_extract, (raw_lengths g p).2.2]; decide
  rw [sampleInBall_prefix ctilde size out complete]
  apply Vector.ext
  intro k hk
  simp only [inputPoly, toRq, Vector.getElem_ofFn, Vector.getElem_map]
  let a : Fin 256 := ⟨k,hk⟩
  change (B.W 12 0 a : Zq) = (out.coeffs[k] : Zq)
  rw [challenge_word wire]
  rcases word_cases (sb_trace decoded rows inputs 39 out complete a) with
    ⟨w,v⟩ | ⟨w,v⟩ | ⟨w,v⟩ <;> rw [w, v] <;> decide

end MldsaGkr.Bridge.BallCells
