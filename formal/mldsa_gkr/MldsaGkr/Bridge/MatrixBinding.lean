import MldsaGkr.Bridge.BallPrefix
import MldsaGkr.Bridge.SamplerStreams
import MldsaGkr.Bridge.MatrixRows

namespace MldsaGkr.Bridge.MatrixBinding
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Lattice
open BallPrefix Records RejectionPrefix MatrixRows SignatureHash SamplerStreams

/-- total word view of the bounded committed stack. -/
def wordView {P : Nat} (g : Stack P) (a : Nat) : UInt64 :=
  if h : a < P*65536 then ⟨g ⟨a,h⟩⟩ else 0

variable {p : Nat} {g : Stack (2^p)} {i : Fin (2^p)} {ρ : Bytes} {t1 : IntPolyVec k}

theorem record_eq (f : Field) : record (wordView g) i f = readField g i f := by
  have same : (fun a : Fin (2^p * 65536) => (wordView g a.val).toBitVec) = g := by
    funext a
    simp [wordView, a.isLt]
  rw [record, same]

private theorem seed_eq (key : pkDecode (readField g i .pk) = some (ρ,t1)) :
    seed (wordView g) i .pk = ρ := by
  obtain ⟨_, shape, _⟩ := MldsaGkr.Bridge.pkDecode_shape _ (raw_lengths g i).1
  simpa only [seed, record_eq] using congrArg Prod.fst (Option.some.inj (shape.symm.trans key))

private theorem stream_triple (s : ShakeStream) (u n d : Nat) (hd : d < 3) (hn : 3*u+3 ≤ n) :
    (prefixBytes s n)[3*u+d]! = byteAt (tripleAt s u) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction u generalizing s with
  | zero =>
    rw [show 3*0+3+m = m+3 by lia]
    interval_cases d <;> rfl
  | succ u ih =>
    rw [show 3*(u+1)+3+m = (3*u+3+m)+3 by lia,
      show 3*(u+1)+d = (3*u+d)+3 by lia]
    simpa only [prefixBytes, List.getElem!_cons_succ, tripleAt, nextTriple]
      using ih (nextTriple s).2

private theorem squeeze_triple (s : ShakeStream) (u d : Nat) (hu : u < 336) (hd : d < 3) :
    (s.squeeze 1008).1[3*u+d]! = byteAt (tripleAt s u) d := by
  have eq := congrArg (fun l : List UInt8 => l[3*u+d]!) (squeeze_parts s 1008).1
  rw [Array.getElem!_toList, stream_triple s u 1008 d hd (by lia)] at eq
  have read (a : Bytes) (j : Nat) : a[j]! = a.data[j]! := by
    simp only [getElem!_def, getElem?_def, ByteArray.size, ByteArray.getElem_eq_getElem_data]
  rw [read]
  exact eq

theorem local_eq (w : Nat) : localWord g i w = (word (wordView g) i w).toBitVec := by
  have addr : i.val + 2^p*w < 2^p*65536 ↔ w < 65536 := by
    constructor
    · contrapose!
      exact fun h => Nat.le_add_left_of_le (Nat.mul_le_mul_left _ h)
    · intro h
      calc
        _ < 2^p*(w+1) := by rw [Nat.mul_succ]; lia
        _ ≤ _ := Nat.mul_le_mul_left _ h
  by_cases h : w < 65536 <;> simp [localWord, word, wordView, addr, h]

private theorem xs_lane (r j : Fin 4) (b l : Nat) (hb : b < 6) (hl : l < 21) :
    xs g i r j b l =
      ((rateState (wordView g) i (8*(stream r j)) 6 (stream r j) b)[l]!).toBitVec := by
  have hs : stream r j < 16 := by unfold stream; have := r.isLt; have := j.isLt; lia
  rw [getElem!_pos (rateState (wordView g) i (8*(stream r j)) 6 (stream r j) b) l (by lia)]
  by_cases mid : b < 5
  · have slot : 8*stream r j+(b+1) < 128 := by lia
    simp [xs, rateState, mid, show b+1 < 6 by lia, stateAt, Permutation.committedState,
      Nat.mod_eq_of_lt slot, Nat.add_assoc]
    exact local_eq _
  · simp [xs, rateState, mid, show ¬ b+1 < 6 by lia, terminal]
    exact local_eq _

private theorem extract_byte (w : UInt64) (k : Nat) :
    w.toBitVec.extractLsb' (8*(k%8)) 8 = (w >>> UInt64.ofNat (8*(k%8))).toUInt8.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec, UInt8.toNat_toBitVec,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' (by
      change 8*(k%8) < 2^64; lia), Nat.mod_eq_of_lt (by lia : 8*(k%8) < 64)]

/-- the SHAKE prefix computation supplies the physical XS byte premise of matrix sampling at this cell. -/
theorem xs_bytes_of_wiring (key : pkDecode (readField g i .pk) = some (ρ,t1))
    (r j : Fin 4) (wire : MatrixWiring (wordView g) i r j) : XSBytes g i ρ r j := by
  intro u hu d hd
  let t : Fin 1008 := ⟨3*u+d, by lia⟩
  let k := 3*(u%56)+d
  have blk : t.val/168 = u/56 := by dsimp [t]; lia
  have off : t.val%168 = k := by dsimp [t,k]; lia
  have h := matrix_stream (wordView g) i r j wire t
  dsimp only at h
  rw [blk, off, seed_eq key] at h
  change _ = ((matrixStream ρ r j).squeeze 1008).1[3*u+d]! at h
  rw [squeeze_triple _ _ _ hu hd] at h
  change (xs g i r j (u/56) (k/8)).extractLsb' (8*(k%8)) 8 = _
  rw [xs_lane r j (u/56) (k/8) (by lia) (by dsimp [k]; lia), extract_byte]
  exact congrArg UInt8.toBitVec h

/-- The AcceptedOutput hypothesis of StageZero.rd_input on the 23 physical coefficient planes. -/
theorem committed_ah_operand (key : pkDecode (readField g i .pk) = some (ρ,t1))
    (cap : 2^p ≤ 2^24) (wire : ∀ r j, MatrixWiring (wordView g) i r j)
    (rows : ∀ r j, RowWiring g i r j) (product : ExactProduct g) :
    ∀ r j f, ((ahValue g i (matrixAddr r j f) : ℤ) : Zq) = (samples ρ r j).get f :=
  ah_operand key cap rows (fun r j => xs_bytes_of_wiring key r j (wire r j)) product

end MldsaGkr.Bridge.MatrixBinding
