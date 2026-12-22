import InnerProver.Pack.Bank

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakGkr (roundsFrom)

def blockSlot (e start b : Nat) := if e < 16 then 8*e+b else SignatureHash.slot (start+b)

def middle (w : Words) (t : Nat) (u : KeccakState) :=
  (List.range' 0 25).foldl (fun a l =>
    (a.set! (iw t l) u[l]!).set! (iw t (25+l)) (roundsFrom 0 12 u)[l]!) w

def lastBank (w : Words) (e : Nat) (u : KeccakState) :=
  (List.range' 0 25).foldl (fun a l => a.set! (term e l) u[l]!) w

def rate (e : Nat) := if e < 16 then 168 else 136

def roundStep (e start blocks : Nat) (input : Nat → KeccakState → KeccakState)
    (st : Spin) (b : Nat) : Spin :=
  let u := if b < blocks then input b st.1 else st.1
  let y := roundsFrom 12 12 (roundsFrom 0 12 u)
  (y,middle st.2.1 (blockSlot e start b) u,if b+1 ≥ blocks then emit y (rate e) st.2.2 else st.2.2)

def journal (e start blocks : Nat) (input : Nat → KeccakState → KeccakState) (w : Words) (k : Nat) :=
  (List.range' 0 k).foldl (roundStep e start blocks input) (Vector.replicate 25 0,w,#[])

theorem journal_next (e s b : Nat) (u : Nat → KeccakState → KeccakState) (w : Words) (k : Nat) :
    journal e s b u w (k+1) = roundStep e s b u (journal e s b u w k) k := by
  rw [journal,List.range'_1_concat,List.foldl_append,Nat.zero_add]; rfl

-- Generalize Values.sponge_fold to the two tree banks. Only the writes and squeeze matter.
theorem journal_eq (w : Words) (e s k : Nat) (a : Array UInt8) :
    ∃ input, let st := journal e s (a.size/rate e+1) input w k
             sponge w e s k a = (lastBank st.2.1 e st.1,st.2.2) := by
  let r := rate e
  let x := a.push (if e < 20 then 31 else 1) ++ Array.replicate ((a.size/r+1)*r-a.size-1) 0
  let pad := x.set! (x.size-1) (x[x.size-1]! ||| 128)
  let input := fun (b : Nat) (u : KeccakState) => (List.range' 0 (r/8)).foldl (fun state l =>
    state.set! l (lane pad (b*r+8*l) state[l]!)) u
  refine ⟨input,?_⟩
  have length (j : Nat) : ([:j] : Std.Legacy.Range).size = j := by simp
  simp only [sponge,Std.Legacy.Range.forIn_eq_forIn_range',length,
    List.forIn_pure_yield_eq_foldl,pure_bind]
  rw [id_forIn (List.range' 0 k) _ _ (roundStep e s (a.size/r+1) input)]
  · unfold journal lastBank; rfl
  intro b st
  unfold roundStep middle emit SignatureHash.laneByte
  by_cases h : b < a.size / (if e < 16 then 168 else 136) + 1 <;>
    by_cases j : b+1 ≥ a.size / (if e < 16 then 168 else 136) + 1 <;>
      simp only [r,rate,h,j,↓reduceIte] <;> rfl

def clearAt (e s k i : Nat) : Prop :=
  (∀ b < k, ∀ l < 50, iw (blockSlot e s b) l ≠ i) ∧ ∀ l < 25, term e l ≠ i

theorem middle_read (w : Words) (t : Nat) (u : KeccakState) (hw : w.size = 43026) (ht : t < 128) :
    (middle w t u).size = 43026 ∧
    (∀ l < 25, (middle w t u)[iw t l]! = u[l]!) ∧
    ∀ i < 43026, (∀ l < 50, iw t l ≠ i) → (middle w t u)[i]! = w[i]! := by
  let P (n : Nat) (a : Words) := a.size = 43026 ∧
    (∀ l < n, a[iw t l]! = u[l]!) ∧ ∀ i < 43026, (∀ l < 50, iw t l ≠ i) → a[i]! = w[i]!
  apply loop (n:=25) 0 w P
  · exact ⟨hw,by simp,fun _ _ _ => rfl⟩
  intro j a h
  obtain ⟨sz,h1,h2⟩ := h
  rw [Nat.zero_add,Array.set!_eq_setIfInBounds,Array.set!_eq_setIfInBounds]
  refine ⟨by simp [sz],?_,?_⟩
  · intro l hl
    rw [set_read _ _ _ _ (by simp [iw,sz]; omega),ite_eq_right (by unfold iw; omega),
      set_read _ _ _ _ (by unfold iw; omega)]
    split
    · next e => rw [show l = j.val by unfold iw at e; omega]
    · next e => exact h1 l (by unfold iw at e; omega)
  · intro i hi h
    rw [set_read _ _ _ _ (by simpa [sz] using hi),ite_eq_right (h _ (by omega)),
      set_read _ _ _ _ (by omega),ite_eq_right (h _ (by omega)),h2 i hi h]

theorem last_read (w : Words) (e : Nat) (u : KeccakState) (hw : w.size = 43026) (he : e < 22) :
    (lastBank w e u).size = 43026 ∧
    (∀ l < 25, (lastBank w e u)[term e l]! = u[l]!) ∧
    ∀ i < 43026, (∀ l < 25, term e l ≠ i) → (lastBank w e u)[i]! = w[i]! := by
  let P (n : Nat) (a : Words) := a.size = 43026 ∧
    (∀ l < n, a[term e l]! = u[l]!) ∧ ∀ i < 43026, (∀ l < 25, term e l ≠ i) → a[i]! = w[i]!
  apply loop (n:=25) 0 w P
  · exact ⟨hw,by simp,fun _ _ _ => rfl⟩
  intro j a h
  obtain ⟨sz,h1,h2⟩ := h
  rw [Nat.zero_add,Array.set!_eq_setIfInBounds]
  refine ⟨by simp [sz],?_,?_⟩
  · intro l hl
    rw [set_read _ _ _ _ (by simp only [term,iw]; omega)]
    split
    · next h => rw [show l = j.val by simp only [term,iw] at h; omega]
    · next h => exact h1 l (by simp only [term,iw] at h; omega)
  · intro i hi h
    rw [set_read _ _ _ _ (by omega),ite_eq_right (h _ j.isLt),h2 i hi h]

end MldsaGkr.Prover.Pack
