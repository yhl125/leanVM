import MldsaGkr.Rows.HintRows

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.Parametric.Hints

abbrev Limb := Fin (2^64)

def packetBits (p : Params) (raw : Bytes) (s : Fin 128) (y py : UInt8) :=
  ((List.range p.k).flatMap fun i => endWires p raw (i+1)) ++
    bits s.val 8 ++ [decide (s.val ≠ 0)] ++ bits y.toNat 8 ++ bits py.toNat 8

def limbs (lo hi : Limb) := bits lo.val 64 ++ bits hi.val 64

def packetOK (xs : List Bool) (lo hi : Limb) :=
  limbs lo hi = xs ++ List.replicate (128-xs.length) false

theorem packet_length (p : Params) (hp : Wide p) (raw : Bytes) (s : Fin 128) (y py : UInt8) :
    (packetBits p raw s y py).length = 8*p.k+25 ∧
    (packetBits p raw s y py).length = (if p.k = 6 then 73 else 89) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem value_inj {xs ys : List Bool} (hn : xs.length = ys.length) (h : value xs = value ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hn.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hn
    | cons y ys =>
      rw [value, value] at h
      have t : xs.length = ys.length := by simpa using hn
      cases x <;> cases y <;> simp at h ⊢ <;> first | omega | exact ih t (by omega)

theorem packet_iff (xs : List Bool) (h : xs.length ≤ 128) (lo hi : Limb) :
    packetOK xs lo hi ↔ value xs = lo.val + 2^64 * hi.val := by
  have hn : (limbs lo hi).length = (xs ++ List.replicate (128-xs.length) false).length := by
    simp [limbs]; omega
  have v : value (limbs lo hi) = lo.val + 2^64 * hi.val := by
    simp only [limbs, value_append, bits_length, value_bits_lt _ _ lo.isLt, value_bits_lt _ _ hi.isLt]
  rw [packetOK, ← v]
  constructor
  · intro e; simp [e]
  · intro e
    exact value_inj hn (by simp [e])

theorem unique_limbs (xs : List Bool) (h : xs.length ≤ 128) :
    ∃! pair : Limb × Limb, packetOK xs pair.1 pair.2 := by
  have bound := (value_lt xs).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  refine ⟨(⟨value xs % 2^64, by omega⟩, ⟨value xs / 2^64, by omega⟩),
    (packet_iff xs h _ _).2 (Nat.mod_add_div _ _).symm, ?_⟩
  rintro ⟨lo,hi⟩ eq
  rw [packet_iff xs h] at eq
  dsimp only at eq
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem extract (xs : List Bool) {lo hi : Limb} (ok : packetOK xs lo hi) (i : Nat) (hi' : i < xs.length) :
    xs[i] = (if i < 64 then lo.val.testBit i else hi.val.testBit (i-64)) := by
  unfold packetOK at ok
  have h : i < (limbs lo hi).length := by rw [ok, List.length_append]; omega
  have h' : (limbs lo hi)[i] = xs[i] := by simp [ok, hi']
  rw [← h']
  unfold limbs at h ⊢
  split
  · rw [List.getElem_append_left (by simp; assumption)]
    simp [bits]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [bits]

theorem both_limbs (p : Params) (hp : Wide p) (raw : Bytes) (s : Fin 128) (y py : UInt8)
    (lo hi : Limb) (ok : packetOK (packetBits p raw s y py) lo hi) :
    let xs := packetBits p raw s y py
    value xs = lo.val + 2^64 * hi.val ∧ hi.val < 2^(8*p.k+25-64) ∧
    (∀ i (h : i < xs.length), xs[i] =
      if i < 64 then lo.val.testBit i else hi.val.testBit (i-64)) ∧
    (∀ i j, i < xs.length → j < xs.length → (i/64, i%64) = (j/64, j%64) → i = j) := by
  have hx := (packet_length p hp raw s y py).1
  have lim := (packet_length p hp raw s y py).2
  have he := (packet_iff _ (by split at lim <;> omega) lo hi).mp ok
  refine ⟨he, ?_, extract _ ok, ?_⟩
  · have b := value_lt (packetBits p raw s y py)
    rw [hx, he] at b
    rcases hp with rfl | rfl <;> norm_num [p65, p87] at b ⊢ <;> omega
  · intro i j _ _ eq
    have := Prod.mk.inj eq
    omega

end MldsaGkr.Rows.Parametric
