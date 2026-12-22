import InnerProver.Values.Pointwise

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs

abbrev Work := Bank × Poly

def solve (m : Poly) (st : Work) (i : Nat) : Option Work := do
  let (a,y) := (List.range' 0 256).foldl (freqStep m st.1 i) (st.2,#[])
  let w := forward (inverse y)
  guard (w.layers[8]! == y)
  return (st.1.set! (4+i) w, a)

theorem last_eq (p : Rq) : (trace p).layers[8]! = vals (ev p) :=
  (trace_layer p 8).trans (full_stage p)

theorem solve_step {x : Signed} {d : Decoded} {m c : Poly} (h : Accepted x d)
    (hm : MatrixValues d.rho m c) (st : Work) (ht : Sources d st.1) (i : Fin 4) :
    solve m st i.val = some (st.1.set! (4+i.val) (trace (d.w i)),st.2 ++ Array.ofFn (qs d i)) := by
  unfold solve
  rw [freq_done h hm ht]
  dsimp only
  rw [inverse_eq, forward_eq,last_eq]
  simp

structure Filled (d : Decoded) (k : Nat) (st : Work) : Prop where
  src : Sources d st.1
  len : st.2.size = k*256
  w : ∀ i : Fin 4, i.val < k → st.1[4+i.val]! = trace (d.w i)
  quotient : ∀ i : Fin 4, i.val < k → ∀ f : Fin 256,
    st.2[i.val*256+f.val]! = qs d i f

theorem fill_next {d : Decoded} {st : Work} (i : Fin 4) (prev : Filled d i.val st) :
    Filled d (i.val+1) (st.1.set! (4+i.val) (trace (d.w i)),st.2 ++ Array.ofFn (qs d i)) := by
  have size := prev.src.len
  rw [Array.set!_eq_setIfInBounds]
  constructor
  · constructor
    · simp [size]
    · intro j
      rw [set_read _ _ _ _ (by omega),ite_eq_right (by omega),prev.src.z]
    · intro j
      rw [set_read _ _ _ _ (by omega),ite_eq_right (by omega),prev.src.t]
    · rw [set_read _ _ _ _ (by omega),ite_eq_right (by omega),prev.src.c]
  · simp [prev.len,Nat.add_mul]
  · intro j hj
    rw [set_read _ _ _ _ (by omega)]
    by_cases e : i = j
    · subst j; simp
    · rw [ite_eq_right (by omega)]
      exact prev.w j (by omega)
  · intro j hj f
    rw [Bridge.SignatureHash.read_append _ _ _ (by rw [prev.len,Array.size_ofFn];omega),prev.len]
    by_cases e : i = j
    · subst j
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left,
        getElem!_pos _ _ (by simp),Array.getElem_ofFn]
    · rw [ite_eq_left (by omega)]
      exact prev.quotient j (by omega) f

private theorem filled_begin (d : Decoded) (ts : Bank) (h : Sources d ts) :
    Filled d 0 (ts,#[]) :=
  ⟨h, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

theorem bank_done {x : Signed} {d : Decoded} {m c : Poly} (h : Accepted x d)
    (hm : MatrixValues d.rho m c) :
    ∃ st, (List.range' 0 4).foldlM (solve m)
      (startBank d.z d.t1 (SampleInBall d.challenge), #[]) = some st ∧ Filled d 4 st := by
  apply loopM (n:=4) (f:=solve m) 0 _ (Filled d) (filled_begin _ _ (sources d))
  intro i st prev
  rw [Nat.zero_add]
  exact ⟨_,solve_step h hm st prev.src i,fill_next i prev⟩

def high (h : Hint) (ts : Bank) : IntPolyVec 4 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    UseHint h[i][j] ((ts[4+i.val]!.layers[0]!)[j.val]! : Zq)

theorem Decoded.high_get (d : Decoded) (r : Fin 4) (t : Fin 256) :
    (d.high.get r).get t =
      UseHint ((d.hints.get r).get t) (((wApprox d.rho d.challenge d.z d.t1).get r).get t) := by
  let w := wApprox d.rho d.challenge d.z d.t1
  have row : d.high.get r = (d.hints.get r).zipWith UseHint (w.get r) :=
    Vector.getElem_zipWith (as:=d.hints) (bs:=w) (f:=fun a b => Vector.zipWith UseHint a b) r.isLt
  refine (congrArg (fun v => Vector.get v t) row).trans ?_
  exact Vector.getElem_zipWith (as:=d.hints.get r) (bs:=w.get r) (f:=UseHint) t.isLt

theorem high_eq {d : Decoded} {st : Work} (h : Filled d 4 st) : high d.hints st.1 = d.high := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let r : Fin 4 := ⟨i,hi⟩
  let t : Fin 256 := ⟨j,hj⟩
  have eq : (st.1[4+i]!.layers[0]!)[j]! =
      (((wApprox d.rho d.challenge d.z d.t1).get r).get t).val := by
    have read : st.1[4+i]! = trace (d.w r) := h.w r hi
    rw [read, ← d.w_fips r]
    have start : (trace (d.w r)).layers[0]! = (stages (d.w r) 0).toArray := trace_layer _ 0
    rw [start]; exact (layer_get _ t).trans (stage_zero _ t)
  simp only [high,Vector.getElem_ofFn,eq,ZMod.natCast_zmod_val]
  exact (d.high_get r t).symm

theorem quotient_ok {d : Decoded} {st : Work} (h : Filled d 4 st) (i : Fin 4) (f : Fin 256) :
    let K := st.2[i.val*256+f.val]!
    1 ≤ K ∧ K ≤ 41902077 ∧ K < 2^26 ∧
    (d.pw i f).S - (frequency (d.w i) f : ℤ) - ((K:ℤ)-q)*q = 0 := by
  obtain ⟨lo,hi,eq,lt,_,zero⟩ := d.pw_ok i f
  dsimp only
  rw [h.quotient i i.isLt, qs,d.w_frequency,Int.toNat_of_nonneg (by omega)]
  exact ⟨by omega,by omega,by omega,zero⟩

end MldsaGkr.Prover.Values
