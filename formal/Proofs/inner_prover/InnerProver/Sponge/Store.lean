import InnerProver.Sponge.Spin

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.StatementTree Bridge.PhysicalKeccak Values
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakGkr (roundsFrom)

def rd (w : Words) (j : Nat) := w[j]!

theorem call_other {e : Nat} (w : Words) (a : Wire) {j : Nat} (h : ¬Touch e j) :
    rd (call w e a).1 j = rd w j := by
  have unchanged (k : Nat) (hk : k ≤ count e) : (runs w e a k).2.1[j]! = w[j]! := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [runs_succ, step]
      rw [store_other _ _ _ _ (fun l hl eq => h (.inl ⟨k,hk,l,hl,eq⟩)),ih (by omega)]
  simp only [rd,call_eq]
  rw [close_other _ _ _ _ (fun l hl eq => h (.inr ⟨l,hl,eq⟩)),unchanged _ le_rfl]

def input (r : Nat → UInt64) (t : Nat) : KeccakState := Vector.ofFn fun l => r (iw t l.val)
def middle (r : Nat → UInt64) (t : Nat) : KeccakState := Vector.ofFn fun l => r (iw t (25+l.val))
def result (r : Nat → UInt64) (t : Nat) := roundsFrom 12 12 (middle r t)
def term (r : Nat → UInt64) (e : Nat) : KeccakState := Vector.ofFn fun l => r (tw e l.val)

structure Stored (r : Nat → UInt64) (e : Nat) (a : Wire) : Prop where
  first : ∀ b < count e, middle r (loc e b) = roundsFrom 0 12 (input r (loc e b))
  head : ∀ l : Fin 25, r (iw (loc e 0) l.val) = chunk e a 0 l.val
  link : ∀ b, b+1 < count e → ∀ l : Fin 25, (result r (loc e b))[l.val] =
    r (iw (loc e (b+1)) l.val) ^^^ chunk e a (b+1) l.val
  last : result r (loc e (count e-1)) = term r e

def On (e : Nat) (r s : Nat → UInt64) := ∀ j, Touch e j → r j = s j

theorem on_later {e f : Nat} (he : e < 22) (hf : f < 22) (ne : e ≠ f) (w : Words) (a : Wire) :
    On e (rd (call w f a).1) (rd w) :=
  fun _ ht => call_other _ _ (disjoint he hf ne ht)

theorem On.trans {e : Nat} {r s u : Nat → UInt64} (a : On e r s) (b : On e s u) : On e r u :=
  fun j hj => (a j hj).trans (b j hj)

theorem run_wide {w : Words} (hw : Wide w) (e : Nat) (a : Wire) (k : Nat) :
    Wide (runs w e a k).2.1 := by simpa only [Wide,runs_size] using hw

theorem call_wide {w : Words} (hw : Wide w) (e : Nat) (a : Wire) :
    Wide (call w e a).1 := by simpa only [Wide,call_size] using hw

private theorem kept {w : Words} {e : Nat} {a : Wire} (he : e < 22) {b : Nat}
    (hb : b < count e) (l : Nat) (hl : l < 50) :
    rd (call w e a).1 (iw (loc e b) l) =
      (runs w e a (b+1)).2.1[iw (loc e b) l]! := by
  let j := iw (loc e b) l
  have ht := (bounds he hb).2
  have hk (k : Nat) (lo : b < k) (hi : k ≤ count e) :
      (runs w e a k).2.1[j]! = (runs w e a (b+1)).2.1[j]! := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases eq : k = b
      · subst k; rfl
      simp only [runs_succ w e a k, step]
      rw [store_other, ih (by omega) (by omega)]
      intro u _ hu
      exact eq (loc_unique he he hi hb (iw_unique (bounds he hi).2 ht hu.symm).1).2
  simp only [rd,call_eq]
  rw [close_other, hk _ hb le_rfl]
  intro u hu
  have := iw_bounds ht hl
  have := (tw_bounds he hu).1
  omega

theorem terminal {w : Words} {e : Nat} {a : Wire} {r : Nat → UInt64}
    (hw : Wide w) (he : e < 22) (onR : On e r (rd (call w e a).1)) :
    term r e = (runs w e a (count e)).1 := by
  apply Vector.ext
  intro l hl
  rw [term, Vector.getElem_ofFn,onR _ (.inr ⟨l,hl,rfl⟩)]
  simp only [call_eq,rd]
  exact close_read (run_wide hw e a _) he _ ⟨l,hl⟩

theorem stored {w : Words} {e : Nat} {a : Wire} {r : Nat → UInt64}
    (hw : Wide w) (he : e < 22) (onR : On e r (rd (call w e a).1)) : Stored r e a := by
  let u (b : Nat) := absorb e a b (runs w e a b).1
  have pair (b : Nat) (hb : b < count e) (l : Fin 25) :
      r (iw (loc e b) l.val) = (u b)[l.val] ∧
      r (iw (loc e b) (25+l.val)) = (roundsFrom 0 12 (u b))[l.val] := by
    have get (k : Nat) (h : k < 50) : r (iw (loc e b) k) =
        (store (runs w e a b).2.1 (loc e b) (u b))[iw (loc e b) k]! := by
      rw [onR _ (.inl ⟨b,hb,k,h,rfl⟩), kept he hb k h, runs_succ]
      simp only [step,u]
    rw [get _ (by omega), get _ (by omega)]
    exact store_read (run_wide hw e a b) (bounds he hb).2 (u b) l
  have mid (b : Nat) (hb : b < count e) : middle r (loc e b) = roundsFrom 0 12 (u b) :=
    by
      apply Vector.ext
      intro l hl
      rw [middle,Vector.getElem_ofFn]
      exact (pair b hb ⟨l,hl⟩).2
  have out (b : Nat) (hb : b < count e) : result r (loc e b) = (runs w e a (b+1)).1 := by
    rw [result,mid b hb,runs_succ]; rfl
  constructor
  · intro b hb
    rw [mid b hb]
    apply congrArg (roundsFrom 0 12)
    apply Vector.ext
    intro l hl
    rw [input,Vector.getElem_ofFn]
    exact (pair b hb ⟨l,hl⟩).1.symm
  · intro l
    rw [(pair 0 (pos_count e) l).1, show u 0 = absorb e a 0 (Vector.replicate 25 0) by rfl,
      absorb_lane,Vector.getElem_replicate,UInt64.zero_xor]
  · intro b hb l
    rw [out b (by omega), (pair (b+1) hb l).1]
    dsimp only [u]
    rw [absorb_lane, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  · have := pos_count e
    rw [out _ (by omega),Nat.sub_add_cancel this,terminal hw he onR]

theorem emitted {w : Words} {e : Nat} {a : Wire} {r : Nat → UInt64}
    (hw : Wide w) (he : e < 22) (onR : On e r (rd (call w e a).1)) (eq : blocks e a = count e) :
    (call w e a).2 = Array.ofFn (n:=rate e) fun j => Bridge.SignatureHash.laneByte (term r e) j.val := by
  have pre (k : Nat) (hk : k < count e) : (runs w e a k).2.2 = #[] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [runs_succ,step,eq,ite_eq_right (Nat.not_le.mpr hk),ih (by omega)]
  have pos := pos_count e
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [terminal hw he onR]
  simp only [call_eq,hk,runs_succ,step,pre k (by omega),eq,ge_iff_le,le_refl,↓reduceIte,emit_eq,
    Array.empty_append]

end MldsaGkr.Prover.Sponge
