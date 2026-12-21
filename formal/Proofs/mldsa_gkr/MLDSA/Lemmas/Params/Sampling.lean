module

public import MLDSA.Spec.Sampling
public import MLDSA.Lemmas.ZEncoding.Bits

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec

/-- Algorithm 29.4,7–10. Advance by exactly the indicated number of XOF bytes. -/
def advance (s : ShakeStream) : Nat → ShakeStream
  | 0 => s
  | k + 1 => advance s.next.2 k

theorem squeeze_cursor (s : ShakeStream) (k : Nat) :
    (s.squeeze k).1.size = k ∧ (s.squeeze k).2 = advance s k := by
  let step := fun (v : ShakeStream × Bytes) (_ : Nat) => (v.1.next.2, v.2.push v.1.next.1)
  have loop (xs : List Nat) (st : ShakeStream) (acc : Bytes) :
      let pair := xs.foldl step (st, acc)
      pair.2.size = acc.size + xs.length ∧ pair.1 = advance st xs.length := by
    induction xs generalizing st acc with
    | nil => simp [advance]
    | cons x xs ih =>
      simpa [step, advance, ← Nat.add_assoc, Nat.add_right_comm] using ih st.next.2 (acc.push st.next.1)
  delta ShakeStream.squeeze
  simpa [List.forIn_pure_yield_eq_foldl, List.range_eq_range', step]
    using loop (List.range k) s ByteArray.empty

/-- Algorithm 29.7–10. Offset k is the first hit, skipping precisely k rejected bytes. -/
def FirstHit (s : ShakeStream) (i k : Nat) : Prop :=
  (∀ t < k, i < (advance s t).next.1.toNat) ∧ (advance s k).next.1.toNat ≤ i

-- Algorithm 29.7–10. Use the original fixed point directly so earlier equation
-- declarations retain their original defining modules.
theorem sampleIndex_step (s : ShakeStream) (i : Nat) :
    sampleIndex s i = if s.next.1.toNat ≤ i then (s.next.1.toNat, s.next.2)
      else sampleIndex s.next.2 i := by
  delta sampleIndex
  exact congrArg (fun f => f s) (sampleIndex.mutual._fix_eq i)

theorem sampleIndex_consumes (s : ShakeStream) (i k : Nat) (hk : FirstHit s i k) :
    sampleIndex s i = ((advance s k).next.1.toNat, advance s (k + 1)) := by
  induction k generalizing s with
  | zero =>
    rw [sampleIndex_step]
    exact ite_eq_left hk.2
  | succ k ih =>
    have miss : i < s.next.1.toNat := hk.1 0 (Nat.succ_pos _)
    rw [sampleIndex_step]
    rw [ite_eq_right (not_le.mpr miss)]
    exact ih s.next.2 ⟨fun t ht => hk.1 (t+1) (Nat.succ_lt_succ ht), hk.2⟩

-- Algorithm 29.2–5,12. The index cursor starts just after the sign bytes.
def signHead (ρ : Bytes) := (shakeInit 136 (BytesToBits ρ)).squeeze 8

def signValue (bits : Message) (t : Nat) : Int := if bits[t]! then -1 else 1

-- Algorithms 13.1–8 and 29.4–5,12.
theorem sign_bits (p : Params) (hp : p.Admissible) (ρ : Bytes) (t : Nat) (ht : t < p.τ) :
    p.τ ≤ 64 ∧ t/8 < 8 ∧
    signValue (BytesToBits (signHead ρ).1) t =
      if (SHAKE256 ρ 8)[t/8]!.toNat.testBit (t%8) then -1 else 1 := by
  obtain ⟨_,_,_,_,_,_,hτ,_⟩ := hp
  have hs : (signHead ρ).1.size = 8 := (squeeze_cursor _ _).1
  refine ⟨hτ, by omega, ?_⟩
  unfold signValue
  rw [ZEncoding.get_bytesToBits _ _ (by omega)]
  rfl

-- Algorithm 29.6–13. A finite fold of sampling steps, still using the unbounded sampleIndex.
def place (c : IntPoly) (i j : Nat) (v : Int) : IntPoly :=
  (c.set! i c[j]!).set! j v

def ballStep (τ' : Nat) (bits : Message) (st : ShakeStream × IntPoly) (i : Nat) :
    ShakeStream × IntPoly :=
  let (j, s) := sampleIndex st.1 i
  (s, place st.2 i j (signValue bits (i + τ' - n)))

def ballState (p : Params) (ρ : Bytes) (t : Nat) : ShakeStream × IntPoly :=
  (List.range' (n - p.τ) t).foldl (ballStep p.τ (BytesToBits (signHead ρ).1))
    ((signHead ρ).2, Vector.replicate n 0)

/-- Algorithm 29.6–10. Each reached rejection loop has a finite first hit. -/
def Returns (p : Params) (ρ : Bytes) : Prop :=
  ∀ t < p.τ, ∃ k, FirstHit (ballState p ρ t).1 (n - p.τ + t) k

-- Algorithm 29.1–14. The fold projects to the actual executable specification.
theorem sampleInBall_eq (p : Params) (hp : p.Admissible) (ρ : Bytes) :
    p.SampleInBall ρ = (ballState p ρ p.τ).2 := by
  obtain ⟨_,_,_,_,_,_,hτ,_⟩ := hp
  have hn : p.τ ≤ n := by unfold n; omega
  unfold Params.SampleInBall
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one, Nat.sub_sub_self hn]
  rfl

-- Algorithm 29.6–13. Both the next cursor and the two writes use the same accepted byte.
theorem sampleInBall_step (p : Params) (hp : p.Admissible) (ρ : Bytes) (t : Nat)
    (ht : t < p.τ) (done : Returns p ρ) :
    let i := n - p.τ + t
    let st := ballState p ρ t
    ∃ k, FirstHit st.1 i k ∧ ballState p ρ (t+1) =
      (advance st.1 (k+1), place st.2 i (advance st.1 k).next.1.toNat
        (signValue (BytesToBits (signHead ρ).1) t)) := by
  obtain ⟨k, hk⟩ := done t ht
  obtain ⟨_,_,_,_,_,_,hτ,_⟩ := hp
  have hi : n - p.τ + t + p.τ - n = t := by unfold n; omega
  refine ⟨k, hk, ?_⟩
  have step : ballState p ρ (t+1) =
      ballStep p.τ (BytesToBits (signHead ρ).1) (ballState p ρ t) (n - p.τ + t) := by
    simp only [ballState, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [step, ballStep, sampleIndex_consumes _ _ _ hk, hi]

-- Algorithm 29.1,11–12. The unvisited suffix is zero.
def weight (c : IntPoly) : Nat := (Finset.univ.filter (fun x : Fin n => c[x.val] ≠ 0)).card

def BallInvariant (c : IntPoly) (i t : Nat) : Prop :=
  weight c = t ∧ (∀ x : Fin n, c[x.val] = 0 ∨ c[x.val] = -1 ∨ c[x.val] = 1) ∧
    ∀ x : Fin n, i ≤ x.val → c[x.val] = 0

theorem weight_place (c : IntPoly) (i j : Nat) (v : Int) (hi : i < n) (hj : j ≤ i)
    (hz : c[i] = 0) (hv : v ≠ 0) : weight (place c i j v) = weight c + 1 := by
  have hj' : j < n := by omega
  let u : Fin n := if c[j] = 0 then ⟨j, hj'⟩ else ⟨i, hi⟩
  have gain (x : Fin n) :
      (if (place c i j v)[x.val] ≠ 0 then 1 else 0 : Nat) =
        (if c[x.val] ≠ 0 then 1 else 0) + (if u = x then 1 else 0) := by
    simp only [place, Vector.getElem_set!, getElem!_pos c j hj', u, Fin.ext_iff]
    split_ifs <;> grind
  unfold weight
  rw [Finset.card_filter, Finset.card_filter]
  simp_rw [gain]
  rw [Finset.sum_add_distrib]
  simp

theorem place_invariant (c : IntPoly) (i j t : Nat) (v : Int) (hi : i < n) (hj : j ≤ i)
    (hv : v = -1 ∨ v = 1) (hc : BallInvariant c i t) :
    BallInvariant (place c i j v) (i+1) (t+1) := by
  have hj' : j < n := by omega
  refine ⟨(weight_place c i j v hi hj (hc.2.2 ⟨i,hi⟩ le_rfl) (by omega)).trans
    (congrArg (· + 1) hc.1), ?_, ?_⟩
  · intro x
    simp only [place, Vector.getElem_set!, getElem!_pos c j hj']
    split
    · exact .inr hv
    · split
      · exact hc.2.1 ⟨j,hj'⟩
      · exact hc.2.1 x
  · intro x hx
    simp only [place, Vector.getElem_set!, ite_eq_right (show j ≠ x.val by omega),
      ite_eq_right (show i ≠ x.val by omega)]
    exact hc.2.2 x (by omega)

-- Algorithm 29.1–14. No cap on the number of rejected bytes.
theorem sampleInBall_weight (p : Params) (hp : p.Admissible) (ρ : Bytes) (done : Returns p ρ) :
    weight (p.SampleInBall ρ) = p.τ ∧
      ∀ x : Fin n, (p.SampleInBall ρ)[x.val] ≠ 0 →
        (p.SampleInBall ρ)[x.val] = -1 ∨ (p.SampleInBall ρ)[x.val] = 1 := by
  have inv (t : Nat) (ht : t ≤ p.τ) :
      BallInvariant (ballState p ρ t).2 (n - p.τ + t) t := by
    induction t with
    | zero => simp [BallInvariant, weight, ballState]
    | succ t ih =>
      obtain ⟨k, hk, step⟩ := sampleInBall_step p hp ρ t ht done
      have old := ih (by omega)
      obtain ⟨_,_,_,_,_,_,hτ,_⟩ := hp
      rw [step, ← Nat.add_assoc]
      apply place_invariant _ _ _ _ _ (by unfold n; omega) hk.2 _ old
      unfold signValue
      split <;> simp
  rw [sampleInBall_eq p hp]
  have h := inv p.τ le_rfl
  exact ⟨h.1, fun x hx => (h.2.1 x).resolve_left hx⟩

end MLDSA.Lemmas.Parametric
