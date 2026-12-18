import MldsaGkr.Bridge.MatrixRows.Rows

namespace MldsaGkr.Bridge.MatrixRows
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Rows Records RejectionPrefix

abbrev Triple := UInt8 × UInt8 × UInt8

def tripleAt (s : ShakeStream) : Nat → Triple
  | 0 => (nextTriple s).1
  | u+1 => tripleAt (nextTriple s).2 u

def byteAt (t : Triple) (d : Nat) := if d = 0 then t.1 else if d = 1 then t.2.1 else t.2.2

/-- the SHAKE prefix computation for the 1,008 bytes of this cell, including the sixth (terminal) block. -/
def XSBytes {P : Nat} (g : Stack P) (p : Fin P) (ρ : Bytes) (r j : Fin 4) : Prop :=
  ∀ u < 336, ∀ d < 3, let k := 3*(u%56)+d
    (xs g p r j (u/56) (k/8)).extractLsb' (8*(k%8)) 8 =
      (byteAt (tripleAt (matrixStream ρ r j) u) d).toBitVec

def candidate (t : Triple) := t.1.toNat + 256*t.2.1.toNat + 65536*(t.2.2.toNat%128)

private theorem candidate_bits (t : Triple) (b : Nat) (hb : b < 23) :
    (candidate t).testBit b = (byteAt t (b/8)).toNat.testBit (b%8) := by
  have hlo : t.1.toNat < 2^8 := t.1.toNat_lt
  have hmid : t.2.1.toNat < 2^8 := t.2.1.toNat_lt
  have low : t.1.toNat + 256*t.2.1.toNat < 2^16 := by lia
  unfold candidate
  rw [Nat.add_comm _ (65536*_), Nat.testBit_two_pow_mul_add _ low]
  rw [Nat.add_comm t.1.toNat _, Nat.testBit_two_pow_mul_add _ hlo]
  by_cases h : b < 8
  · simp [h, show b < 16 by lia, byteAt, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  by_cases h' : b < 16
  · simp [h, h', byteAt, show b/8 = 1 by lia, show b%8 = b-8 by lia]
  · simp [h', byteAt, show b/8 = 2 by lia, show b%8 = b-16 by lia]
    change (t.2.2.toNat % 2^7).testBit _ = _
    rw [Nat.testBit_mod_two_pow]; simp [show b-16 < 7 by lia]

variable {P : Nat} {g : Stack P} {p : Fin P} {ρ : Bytes} {r j : Fin 4}

theorem row_candidate (rows : RowWiring g p r j) (bytes : XSBytes g p ρ r j)
    (u : Nat) (hu : u < 336) :
    val (xaCol g p r j u) = candidate (tripleAt (matrixStream ρ r j) u) := by
  let t := tripleAt (matrixStream ρ r j) u
  have hv : candidate t < 2^23 := by
    have := t.1.toNat_lt
    have := t.2.1.toNat_lt
    unfold candidate; lia
  apply Eq.trans _ (bitValue_of_testBit (candidate t) 23 hv)
  apply bitValue_congr
  intro b hb
  rw [candidate_bits t b hb, rows.matrixCandidate u hu b hb]
  let k := 3*(u%56)+b/8
  have hk : k/8 = (24*(u%56)+b)/64 := by dsimp [k]; lia
  have hs : 8*(k%8)+b%8 = (24*(u%56)+b)%64 := by dsimp [k]; lia
  have he := congrArg (fun w : BitVec 8 => w.getLsbD (b%8)) (bytes u hu (b/8) (by lia))
  change ((xs g p r j (u/56) (k/8)).extractLsb' (8*(k%8)) 8).getLsbD (b%8) = _ at he
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt b (by decide : 0 < 8), decide_true,
    Bool.true_and, hk, hs] at he
  simpa only [← BitVec.testBit_toNat, UInt8.toNat_toBitVec, t] using he

theorem prefix_step (s : ShakeStream) (u : Nat) :
    acceptedPrefix s (u+1) = acceptedPrefix s u ++ (decode (tripleAt s u)).toList := by
  have snoc (s : ShakeStream) : triples s (u+1) = triples s u ++ [tripleAt s u] := by
    induction u generalizing s with
    | zero => rfl
    | succ u ih => exact congrArg (List.cons (nextTriple s).1) (ih (nextTriple s).2)
  simp only [acceptedPrefix, snoc, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases decode (tripleAt s u) <;> rfl

theorem before (rows : RowWiring g p r j) (bytes : XSBytes g p ρ r j) (u : Nat) (hu : u ≤ 336) :
    ord (xaCol g p r j u) = (acceptedPrefix (matrixStream ρ r j) u).length := by
  suffices ord (xaCol g p r j u) ≤ u ∧
      ord (xaCol g p r j u) = (acceptedPrefix (matrixStream ρ r j) u).length from this.2
  induction u with
  | zero =>
    have h : ord (xaCol g p r j 0) = 0 := counter_read rows.seed
    exact ⟨h.le, h⟩
  | succ u ih =>
    obtain ⟨bound, prev⟩ := ih (by lia)
    have step := (rows.copy u (by lia)).trans (xa_ports _ (rows.accept u (by lia))).2
    rw [prefix_step, List.length_append, ← prev]
    rw [show ord (xaCol g p r j (u+1)) = _ from counter_read step,
      row_candidate rows bytes u (by lia)]
    let t := tripleAt (matrixStream ρ r j) u
    change _ ∧ _ = _ + (if candidate t < q then some (candidate t : Zq) else none).toList.length
    by_cases hc : candidate t < q <;>
      simp [← show t = tripleAt (matrixStream ρ r j) u from rfl, hc] <;> lia

/-- Split the full accepted sequence immediately after row u, retaining repetitions. -/
theorem prefix_tail (s : ShakeStream) (u v : Nat) (h : u ≤ v) :
    ∃ tail, acceptedPrefix s v = acceptedPrefix s u ++ tail := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨tail, eq⟩ := ih (by lia)
    exact ⟨_, by rw [Nat.add_succ, prefix_step, eq, List.append_assoc]⟩

end MldsaGkr.Bridge.MatrixRows
