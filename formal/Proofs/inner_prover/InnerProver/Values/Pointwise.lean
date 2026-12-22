import InnerProver.Values.Matrix
import InnerProver.Values.Inverse

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs

abbrev Bank := Array Transform

def startStep (z : PolyVec 4) (t : IntPolyVec 4) (a : Bank) (i : Nat) :=
  (a.set! i (forward (vals z[i]!))).set! (8+i) (forward (vals (scaleT1 t[i]!)))

def startBank (z : IntPolyVec 4) (t : IntPolyVec 4) (c : IntPoly) :=
  ((List.range' 0 4).foldl (startStep (z.map toRq) t) (Array.replicate 13 default)).set! 12
    (forward (vals (toRq c)))

structure Sources (d : Decoded) (ts : Bank) : Prop where
  len : ts.size = 13
  z : ∀ j : Fin 4, ts[j.val]! = trace (toRq (d.z.get j))
  t : ∀ j : Fin 4, ts[8+j.val]! = trace (scaleT1 (d.t1.get j))
  c : ts[12]! = trace (toRq (SampleInBall d.challenge))

theorem vector_read {α : Type} [Inhabited α] (a : Vector α 4) (i : Fin 4) :
    a[i.val]! = a.get i := by rw [getElem!_pos a _ i.isLt]; rfl

theorem sources (d : Decoded) :
    Sources d (startBank d.z d.t1 (SampleInBall d.challenge)) := by
  let P (k : Nat) (a : Bank) := a.size = 13 ∧ ∀ j : Fin 4, j.val < k →
    a[j.val]! = trace (toRq (d.z.get j)) ∧ a[8+j.val]! = trace (scaleT1 (d.t1.get j))
  have init : P 0 (Array.replicate 13 default) := by simp [P]
  have step (i : Fin 4) (ts : Bank) (h : P i.val ts) :
      P (i.val+1) (startStep (d.z.map toRq) d.t1 ts (0+i.val)) := by
    simp only [Nat.zero_add,startStep,Array.set!_eq_setIfInBounds,forward_eq]
    refine ⟨by simp [h.1],?_⟩
    intro j hj
    have b := h.1
    rw [set_read _ _ _ j.val (by simp [b];omega),set_read _ _ _ j.val (by omega),
      set_read _ _ _ (8+j.val) (by simp [b]; omega),set_read _ _ _ (8+j.val) (by omega),
      ite_eq_right (by omega : 8+i.val ≠ j.val),ite_eq_right (by omega : i.val ≠ 8+j.val)]
    by_cases eq : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,vector_read _ i]
      have map : (d.z.map toRq).get i = toRq (d.z.get i) := Vector.getElem_map _ i.isLt
      exact ⟨congrArg trace map,congrArg (fun x => trace (scaleT1 x)) (vector_read d.t1 i)⟩
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      exact h.2 j (by omega)
  obtain ⟨size,read⟩ := loop (n:=4) (f:=startStep (d.z.map toRq) d.t1) 0 _ P init step
  unfold startBank
  rw [Array.set!_eq_setIfInBounds,forward_eq]
  constructor
  · simp [size]
  · intro j; rw [set_read _ _ _ _ (by omega),ite_eq_right (by omega)]; exact (read j j.isLt).1
  · intro j; rw [set_read _ _ _ _ (by omega),ite_eq_right (by omega)]; exact (read j j.isLt).2
  · rw [set_read _ _ _ _ (by omega),ite_eq_left rfl]

def dot (m : Poly) (ts : Bank) (i f : Nat) : Nat :=
  (List.range' 0 4).foldl (fun sum j =>
    sum + m[(4*i+j)*256+f]! * (ts[j]!.layers[8]!)[f]!) 0

def diff (m : Poly) (ts : Bank) (i f : Nat) : ℤ :=
  (dot m ts i f : ℤ) - ((ts[12]!.layers[8]!)[f]! * (ts[8+i]!.layers[8]!)[f]! : Nat)

theorem sum4 (a : Nat → Nat) :
    (List.range' 0 4).foldl (fun s j => s+a j) 0 = ∑ j : Fin 4, a j.val := by
  rw [Fin.sum_univ_four]
  change 0+a 0+a 1+a 2+a 3 = a 0+a 1+a 2+a 3
  rw [Nat.zero_add]

theorem diff_eq {x : Signed} {d : Decoded} {m c : Poly} {ts : Bank}
    (h : Accepted x d) (hm : MatrixValues d.rho m c) (ht : Sources d ts)
    (i : Fin 4) (f : Fin 256) : diff m ts i.val f.val = (d.pw i f).S := by
  have he : dot m ts i.val f.val = ∑ j, d.a i f j * d.zWord f j := by
    unfold dot
    rw [sum4 (fun j => m[(4*i.val+j)*256+f.val]! * (ts[j]!.layers[8]!)[f.val]!)]
    apply Finset.sum_congr rfl
    intro j _
    rw [hm.getA h i j f, ht.z j, trace_last]; rfl
  rw [diff, he, ht.c, ht.t i, trace_last, trace_last]
  rfl

def freqStep (m : Poly) (ts : Bank) (i : Nat) (st : Poly × Poly) (f : Nat) :=
  let s := diff m ts i f
  (st.1.push ((q : ℤ) + s/q).toNat, st.2.push (s%q).toNat)

def qs (d : Decoded) (i : Fin 4) (f : Fin 256) := (d.pw i f).K.toNat

theorem freq_done {x : Signed} {d : Decoded} {m c : Poly} {ts : Bank}
    (h : Accepted x d) (hm : MatrixValues d.rho m c) (ht : Sources d ts)
    (i : Fin 4) (a : Poly) :
    (List.range' 0 256).foldl (freqStep m ts i.val) (a,#[]) =
      (a ++ Array.ofFn (qs d i), vals (ev (d.w i))) := by
  let ys (f : Fin 256) := (d.pw i f).Y
  have y : tab ys 256 = vals (ev (d.w i)) := by
    rw [← full_stage]
    apply array_eq (by simp)
    intro j hj
    rw [size_tab] at hj
    refine (tab_read ys hj hj).trans (Eq.trans ?_ (layer_get _ ⟨j,hj⟩).symm)
    exact (d.w_frequency i ⟨j,hj⟩).symm
  let P (k : Nat) (u : Poly × Poly) := u = (a ++ tab (qs d i) k, tab ys k)
  rw [← y, ← tab_full (qs d i)]
  apply loop (n:=256) (f:=freqStep m ts i.val) 0 (a,#[]) P
  · simp [P,tab]
  intro f b hb
  unfold P at hb
  simp only [P, freqStep,hb,Nat.zero_add,diff_eq h hm ht i f,
    ← tab_push (qs d i) f, ← tab_push ys f, Array.append_push]
  simp only [qs,ys,Decoded.pw,pointwise]

end MldsaGkr.Prover.Values
