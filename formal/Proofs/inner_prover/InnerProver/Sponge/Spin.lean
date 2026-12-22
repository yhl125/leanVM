import InnerProver.Sponge.Frame

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.StatementTree Bridge.PhysicalKeccak Values
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakGkr (roundsFrom)

def store (w : Words) (t : Nat) (s : KeccakState) :=
  let mid := roundsFrom 0 12 s
  (List.range' 0 25).foldl (fun v l =>
    (v.set! (iw t l) s[l]!).set! (iw t (25+l)) mid[l]!) w

def closeBank (w : Words) (e : Nat) (s : KeccakState) :=
  (List.range' 0 25).foldl (fun v l => v.set! (tw e l) s[l]!) w

def perm (s : KeccakState) := roundsFrom 12 12 (roundsFrom 0 12 s)

def step (e : Nat) (a : Wire) (v : Spin) (b : Nat) : Spin :=
  let u := absorb e a b v.1
  let y := perm u
  (y, store v.2.1 (loc e b) u, if b+1 ≥ blocks e a then emit y (rate e) v.2.2 else v.2.2)

def runs (w : Words) (e : Nat) (a : Wire) (k : Nat) :=
  (List.range' 0 k).foldl (step e a) (Vector.replicate 25 0,w,#[])

theorem runs_succ (w : Words) (e : Nat) (a : Wire) (k : Nat) :
    runs w e a (k+1) = step e a (runs w e a k) k := by
  unfold runs
  rw [List.range'_1_concat, List.foldl_append, Nat.zero_add]; rfl

-- Generalize Values.sponge_fold across both domain suffixes.
theorem call_eq (w : Words) (e : Nat) (a : Wire) :
    call w e a =
      let st := runs w e a (count e)
      (closeBank st.2.1 e st.1, st.2.2) := by
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  simp only [call, sponge, Std.Legacy.Range.forIn_eq_forIn_range', length,
    List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [id_forIn (List.range' 0 (count e)) _ _ (step e a)]
  · rfl
  intro b st
  unfold step absorb mixIn lane emit Bridge.SignatureHash.laneByte padded blocks rate suffix loc store perm
  dsimp
  split_ifs <;> rfl

def Wide (w : Words) := 8192 ≤ w.size

theorem store_size (w : Words) (t : Nat) (s : KeccakState) :
    (store w t s).size = w.size := by
  unfold store
  apply loop (n:=25) 0 w (fun _ v => v.size = w.size) rfl
  intros; simp_all

theorem close_size (w : Words) (e : Nat) (s : KeccakState) :
    (closeBank w e s).size = w.size := by
  apply loop (n:=25) 0 w (fun _ v => v.size = w.size) rfl
  intros; simp_all

theorem runs_size (w : Words) (e : Nat) (a : Wire) (k : Nat) :
    (runs w e a k).2.1.size = w.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [runs_succ,step,store_size,ih]

theorem call_size (w : Words) (e : Nat) (a : Wire) : (call w e a).1.size = w.size := by
  simp only [call_eq,close_size,runs_size]

theorem store_other (w : Words) (t : Nat) (s : KeccakState) (j : Nat)
    (ne : ∀ l < 50, j ≠ iw t l) : (store w t s)[j]! = w[j]! := by
  unfold store
  apply loop (n:=25) 0 w (fun _ v => v[j]! = w[j]!) rfl
  intro l v h
  rw [Nat.zero_add,Array.getElem!_set!_ne _ _ _ _ (Ne.symm (ne (25+l.val) (by omega))),
      Array.getElem!_set!_ne _ _ _ _ (Ne.symm (ne l.val (by omega))),h]

theorem close_other (w : Words) (e : Nat) (s : KeccakState) (j : Nat)
    (ne : ∀ l < 25, j ≠ tw e l) : (closeBank w e s)[j]! = w[j]! := by
  apply loop (n:=25) 0 w (fun _ v => v[j]! = w[j]!) rfl
  intro l v h
  rw [Nat.zero_add,Array.getElem!_set!_ne _ _ _ _ (Ne.symm (ne l.val l.isLt)),h]

theorem store_read {w : Words} (hw : Wide w) {t : Nat} (ht : t < 128)
    (s : KeccakState) (l : Fin 25) :
    (store w t s)[iw t l.val]! = s[l.val] ∧
    (store w t s)[iw t (25+l.val)]! = (roundsFrom 0 12 s)[l.val] := by
  let P (k : Nat) (v : Words) := v.size = w.size ∧ (l.val < k →
    v[iw t l.val]! = s[l.val] ∧ v[iw t (25+l.val)]! = (roundsFrom 0 12 s)[l.val])
  suffices P 25 (store w t s) from this.2 l.isLt
  unfold store
  apply loop (n:=25) 0 w P
  · simp [P]
  intro j v h
  have sz := h.1
  refine ⟨by simp [sz], fun lt => ?_⟩
  have lo := iw_bounds ht (show l.val < 50 by omega)
  have hi := iw_bounds ht (show 25+l.val < 50 by omega)
  unfold Wide at hw
  simp only [Nat.zero_add,Array.set!_eq_setIfInBounds]
  rw [set_read _ _ _ _ (by rw [Array.size_setIfInBounds]; omega), set_read v _ _ _ (by omega),
      set_read _ _ _ _ (by rw [Array.size_setIfInBounds]; omega), set_read v _ _ _ (by omega)]
  simp only [iw, Nat.mul_right_inj (show 128 ≠ 0 by decide),
    Nat.add_left_cancel_iff]
  by_cases eq : j.val = l.val
  · simp [eq, getElem!_pos]
  · simpa [iw, eq,show 25+j.val ≠ l.val by omega,show j.val ≠ 25+l.val by omega] using
      h.2 (by omega)

theorem close_read {w : Words} (hw : Wide w) {e : Nat} (he : e < 22)
    (s : KeccakState) (l : Fin 25) : (closeBank w e s)[tw e l.val]! = s[l.val] := by
  let P (k : Nat) (v : Words) := v.size = w.size ∧ (l.val < k → v[tw e l.val]! = s[l.val])
  suffices P 25 (closeBank w e s) from this.2 l.isLt
  apply loop (n:=25) 0 w P
  · simp [P]
  intro j v h
  have sz := h.1
  refine ⟨by simp [sz], fun lt => ?_⟩
  have lo := (tw_bounds he l.isLt).2
  unfold Wide at hw
  rw [Array.set!_eq_setIfInBounds,set_read _ _ _ _ (by omega), Nat.zero_add]
  split
  · next eq =>
    rw [(tw_unique he he j.isLt l.isLt eq).2, getElem!_pos s l.val l.isLt]
  · next ne =>
    have : j.val ≠ l.val := fun eq => ne (congrArg (tw e) eq)
    exact h.2 (by omega)

end MldsaGkr.Prover.Sponge
