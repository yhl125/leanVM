import InnerProver.Pack.Journal

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open LeanVM.Semantics (KeccakState)
open SignatureHash (read_append laneByte)
variable {w : Words} {e s k : Nat}

def Safe (e s k : Nat) := e < 22 ∧ if e < 16 then k ≤ 6 else s+k ≤ 32

theorem Safe.slot (h : Safe e s k) {b : Nat} (hb : b < k) : blockSlot e s b < 128 := by
  unfold blockSlot SignatureHash.slot
  have := h.2
  split_ifs at * <;> omega

theorem Safe.mono (h : Safe e s k) {j : Nat} (hj : j ≤ k) : Safe e s j := by
  unfold Safe at *
  split_ifs at * <;> omega

theorem journal_keep (hw : w.size = 43026) (h : Safe e s k) (blocks : Nat)
    (f : Nat → KeccakState → KeccakState) :
    let a := (journal e s blocks f w k).2.1
    a.size = 43026 ∧ ∀ i < 43026, (∀ b < k, ∀ l < 50, iw (blockSlot e s b) l ≠ i) → a[i]! = w[i]! := by
  induction k with
  | zero => exact ⟨hw,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨sz,keep⟩ := ih (h.mono (by omega))
    rw [journal_next]
    dsimp only [roundStep]
    have m := middle_read _ _ (if k < blocks then f k (journal e s blocks f w k).1
      else (journal e s blocks f w k).1) sz (h.slot (Nat.lt_succ_self k))
    exact ⟨m.1,fun i hi dis => (m.2.2 i hi (dis k (by omega))).trans
      (keep i hi (fun b hb => dis b (by omega)))⟩

theorem sponge_keep (hw : w.size = 43026) (h : Safe e s k) (a : Array UInt8) :
    (sponge w e s k a).1.size = 43026 ∧ ∀ i < 43026, clearAt e s k i →
      (sponge w e s k a).1[i]! = w[i]! := by
  obtain ⟨f,eq⟩ := journal_eq w e s k a
  have j := journal_keep hw h (a.size/rate e+1) f
  have l := last_read _ _ (journal e s (a.size/rate e+1) f w k).1 j.1 h.1
  have E := congrArg Prod.fst eq
  dsimp only at E
  rw [E]
  exact ⟨l.1,fun i hi c => (l.2.2 i hi c.2).trans (j.2 i hi c.1)⟩

def tap (e s k b l : Nat) :=
  if b+1 < k then iw (blockSlot e s (b+1)) l else term e l

theorem journal_tap (hw : w.size = 43026) (h : Safe e s k)
    (f : Nat → KeccakState → KeccakState) (b l : Nat) (hb : b < k) (hl : l < 25) :
    let st := journal e s 1 f w k
    (lastBank st.2.1 e st.1)[tap e s k b l]! =
      (journal e s 1 f w (b+1)).1[l]! := by
  have sz := (journal_keep hw h 1 f).1
  have d := last_read _ _ (journal e s 1 f w k).1 sz h.1
  dsimp only [tap]
  split
  · next hit =>
    have t := h.slot hit
    rw [d.2.2 _ (by unfold iw; omega) (by intro j hj; simp only [term,iw]; omega)]
    clear sz d
    induction k with
    | zero => omega
    | succ k ih =>
      rw [journal_next]
      let st := journal e s 1 f w k
      have m := middle_read _ _ (if k < 1 then f k st.1 else st.1)
        (journal_keep hw (h.mono (Nat.le_succ k)) 1 f).1 (h.slot (Nat.lt_succ_self k))
      dsimp only [roundStep]
      by_cases eq : k = b+1
      · subst k; exact m.2.1 l hl
      · rw [m.2.2 _ (by unfold iw; omega) (by
          intro j hj
          have tk := h.slot (Nat.lt_succ_self k)
          simp only [iw,blockSlot,SignatureHash.slot] at *
          split_ifs at * <;> omega)]
        exact ih (h.mono (by omega)) (by omega) (by omega)
  · next miss =>
    have e' : b+1 = k := by omega
    rw [e']
    exact d.2.1 l hl

theorem journal_byte (e s : Nat) (f : Nat → KeccakState → KeccakState) (w : Words) (k : Nat) :
    let run := journal e s 1 f w
    (run k).2.2.size = k*rate e ∧ ∀ b < k, ∀ j < rate e,
      (run k).2.2[b*rate e+j]! = laneByte (run (b+1)).1 j := by
  intro run
  induction k with
  | zero => exact ⟨(Nat.zero_mul _).symm,by simp⟩
  | succ k ih =>
    have step : (run (k+1)).2.2 = (run k).2.2 ++ Array.ofFn
        (n:=rate e) (fun i => laneByte (run (k+1)).1 i.val) := by
      rw [← emit_eq]
      unfold run
      rw [journal_next]
      dsimp only [roundStep]
      rw [ite_eq_left (show k+1 ≥ 1 by omega)]
    rw [step]
    refine ⟨by simp [ih.1,Nat.succ_mul],?_⟩
    intro b hb j hj
    have le := Nat.mul_le_mul_right (rate e) (show b ≤ k by omega)
    rw [read_append _ _ _ (by rw [ih.1,Array.size_ofFn]; omega),ih.1]
    by_cases prev : b < k
    · have lt := Nat.mul_le_mul_right (rate e) prev
      rw [Nat.succ_mul] at lt
      rw [ite_eq_left (by omega),ih.2 b prev j hj]
    · rw [show b = k by omega,ite_eq_right (by omega),Nat.add_sub_cancel_left,
        getElem!_pos _ _ (by simpa using hj),Array.getElem_ofFn]

theorem echo (hw : w.size = 43026) (h : Safe e s k) {a : Array UInt8} (ha : a.size < rate e)
    (b j i : Nat) (hb : b < k) (hj : j < rate e) (hi : i < 8) :
    let out := sponge w e s k a
    out.2[b*rate e+j]!.toNat.testBit i =
      lsb (8*(j%8)+i) out.1[tap e s k b (j/8)]! := by
  obtain ⟨f,eq⟩ := journal_eq w e s k a
  dsimp only at eq ⊢
  have hl : j/8 < 25 := by unfold rate at hj; split at hj <;> omega
  rw [eq,Nat.div_eq_of_lt ha]
  dsimp only
  rw [(journal_byte e s f w k).2 b hb j hj,journal_tap hw h f b _ hb hl,laneByte,
    UInt64.toNat_toUInt8,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' (by change 8*(j%8) < 2^64; omega),
    Nat.mod_eq_of_lt (by omega),Nat.testBit_shiftRight]
  rfl

end MldsaGkr.Prover.Pack
