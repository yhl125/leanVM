import InnerProver.Sponge.Bytes

namespace MldsaGkr.Prover.Sponge
open Inputs Values MLDSA.Spec MldsaGkr.Lattice

theorem afterLoop {α : Type} {n : Nat} {f : α → Nat → Option α} {u v : α}
    (P : Nat → α → Prop) (init : P 0 u)
    (next : ∀ i : Fin n, ∀ x y, P i.val x → f x i.val = some y → P (i.val+1) y)
    (h : (List.range' 0 n).foldlM f u = some v) : P n v := by
  suffices ∀ k ≤ n, ∀ a, (List.range' 0 k).foldlM f u = some a → P k a from this n le_rfl v h
  intro k hk
  induction k with
  | zero =>
    intro a ha
    change some u = some a at ha
    exact Option.some.inj ha ▸ init
  | succ k ih =>
    intro a ha
    rw [List.range'_1_concat,List.foldlM_append,Nat.zero_add] at ha
    obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp ha
    exact next ⟨k,hk⟩ x a (ih (by omega) x hx) (by simpa using he)

theorem guard_true {p : Prop} [Decidable p] {v : Unit} (h : (guard p : Option Unit) = some v) :
    p := by by_contra ne; simp [guard,ne] at h

-- Size alone is needed to exclude writes across the following message field.
def Lengths (k : Nat) (st : Work) :=
  st.2.size = k*256 ∧ st.1.size = 13 ∧ ∀ m < 13, m < 4 ∨ 8 ≤ m ∨ m < 4+k →
    ∀ h < 8, (st.1[m]!.layers[h+1]!).size = 256

private theorem trace_len (p : Rq) (h : Nat) (hh : h < 8) :
    ((trace p).layers[h+1]!).size = 256 := by simp [trace,getElem!_pos,show h+1 < 9 by omega]

private theorem seed_len (d : Decoded) (c : IntPoly) :
    Lengths 0 (startBank d.z d.t1 c,#[]) := by
  let z := startBank d.z d.t1 c
  have eq : z = (startBank d.z d.t1 (SampleInBall d.challenge)).set! 12 (trace (toRq c)) := by
    unfold z startBank
    rw [forward_eq,Array.set!_eq_setIfInBounds,Array.set!_eq_setIfInBounds,
      Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
  have src := sources d
  have len := src.len
  change Lengths 0 (z,#[])
  rw [eq,Array.set!_eq_setIfInBounds]
  refine ⟨rfl,by simp [len],?_⟩
  intro m hm h h' hh
  dsimp only
  rw [set_read _ _ _ _ (by omega)]
  by_cases e : m = 12
  · rw [ite_eq_left e.symm]; exact trace_len _ _ hh
  rw [ite_eq_right (Ne.symm e)]
  by_cases low : m < 4
  · rw [show _[m]! = _ from src.z ⟨m,low⟩]
    exact trace_len _ _ hh
  have t := src.t ⟨m-8,by omega⟩
  simp only [show 8+(m-8)=m by omega] at t
  rw [t]
  exact trace_len _ _ hh

private theorem freq_len (m : Poly) (ts : Bank) (i : Nat) (a : Poly) :
    let y := (List.range' 0 256).foldl (freqStep m ts i) (a,#[])
    y.1.size = a.size+256 ∧ ∃ p : Rq, y.2 = vals (ev p) := by
  let v : Rq := Vector.ofFn fun f => (diff m ts i f.val : Zq)
  let g : Fin 256 → Nat := fun f => (diff m ts i f.val % q).toNat
  have eq : tab g 256 = vals v := by
    apply array_eq (by simp [vals,n])
    intro j hj
    rw [size_tab] at hj
    rw [tab_read g hj hj]
    refine Eq.trans ?_ (vals_get v ⟨j,hj⟩).symm
    have e : v.get ⟨j,hj⟩ = (diff m ts i j : Zq) :=
      Vector.getElem_ofFn (f := fun f : Fin n => (diff m ts i f.val : Zq)) (show j < n from hj)
    refine Eq.trans ?_ (congrArg ZMod.val e).symm
    unfold g
    rw [← ZMod.val_intCast,Int.toNat_natCast]
  have rep : ∀ v : Rq, ∃ p, v = ev p := fun t =>
    ⟨coefficientsFromSamples t,(ev_inverse t).1.symm⟩
  obtain ⟨p,hp⟩ := rep v
  rw [hp] at eq
  let P (k : Nat) (u : Poly × Poly) := u.1.size = a.size+k ∧ u.2 = tab g k
  intro y
  have h : P 256 y := by
    apply loop (n:=256) (f:=freqStep m ts i) 0 (a,#[]) P ⟨rfl,rfl⟩
    intro j u hu
    simp only [P, freqStep, Array.size_push, hu.1, hu.2, Nat.zero_add, ← tab_push g j]
    exact ⟨by omega, rfl⟩
  exact ⟨h.1,p,h.2.trans eq⟩

private theorem solve_len (m : Poly) (i : Fin 4) (u v : Work)
    (p : Lengths i.val u) (h : solve m u i.val = some v) : Lengths (i.val+1) v := by
  have data := freq_len m u.1 i.val u.2
  let y := (List.range' 0 256).foldl (freqStep m u.1 i.val) (u.2,#[])
  have sz : y.1.size = u.2.size+256 := data.1
  obtain ⟨t,ht⟩ : ∃ t, y.2 = vals (ev t) := data.2
  unfold solve at h
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp h
  have out : (u.1.set! (4+i.val) (forward (inverse y.2)), y.1) = v := Option.some.inj r
  rw [← out,ht,inverse_eq,forward_eq,Array.set!_eq_setIfInBounds]
  refine ⟨by simp [sz,p.1,Nat.add_mul],by simp [p.2.1],?_⟩
  intro j hj h' b hb
  dsimp only
  rw [set_read _ _ _ _ (by rw [p.2.1]; exact hj)]
  split
  · exact trace_len _ _ hb
  · exact p.2.2 j hj (by omega) b hb

theorem lengths (d : Decoded) (m : Poly) (cells : Array IntPoly) (seed : Bank) (st : Work)
    (hs : seedLoop (d.z.map toRq) d.t1 = some seed)
    (hr : runBank m cells seed = some st) : Lengths 4 st := by
  have length : ([:4] : Std.Legacy.Range).size = 4 := rfl
  have run : (List.range' 0 4).foldlM (solve m) (startBank d.z d.t1 cells[39]!,#[]) = some st := by
    have H : (do let seed ← seedLoop (d.z.map toRq) d.t1
                 runBank m cells seed) = some st := Option.bind_eq_some_iff.mpr ⟨_,hs,hr⟩
    simp only [seedLoop,runBank,Std.Legacy.Range.forIn_eq_forIn_range',length,
      List.forIn_pure_yield_eq_foldl,pure_bind] at H
    exact (option_forIn _ _ _ (solve m) (solveLoop_eq m)).symm.trans H
  exact afterLoop Lengths (seed_len d _) (solve_len m) run

end MldsaGkr.Prover.Sponge
