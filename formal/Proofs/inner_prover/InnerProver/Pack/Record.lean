import InnerProver.Pack.Streams

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec

theorem matrix_stored (rho : Bytes) (len : rho.size = 32) (k : Nat) (hk : k ≤ 16)
    (st : MState)
    (e : (List.range' 0 k).foldlM (matrixStep rho) (Array.replicate 43026 0,#[],#[]) = some st) :
    Clean st.1 ∧ ∀ u : Fin 16, u.val < k → Reads st.1 u.val (bytes (stream rho u) (3*336)) := by
  induction k generalizing st with
  | zero =>
    rw [List.range'_zero,List.foldlM_nil] at e
    cases e
    exact ⟨⟨by simp,by intro i _ hi; simp [getElem!_pos,hi]⟩,by simp⟩
  | succ k ih =>
    rw [List.range'_1_concat,List.foldlM_append] at e
    obtain ⟨v,prev,step⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨clean,reads⟩ := ih (by omega) _ prev
    let a := rho.data ++ #[(k%4).toUInt8,(k/4).toUInt8]
    have safe : Safe k 0 6 := ⟨by omega,by rw [ite_eq_left (show k < 16 from hk)]⟩
    have eq : st.1 = (sponge v.1 k 0 6 a).1 := by
      simp only [List.foldlM_cons,List.foldlM_nil,Nat.zero_add,bind_pure] at step
      unfold matrixStep at step
      obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
      cases step
      rfl
    rw [eq]
    refine ⟨clean.run safe a,?_⟩
    intro u hu
    by_cases hit : u.val = k
    · subst k
      have size : a.size < rate u.val := by
        change rho.data.size = 32 at len
        simp [a,rate,u.isLt,len]
      have out := read_new clean.1 (.inl u.isLt) size
      simp only [first,span,u.isLt,ite_true] at out
      rw [← matrix_bytes rho len u v.1]
      exact out
    exact (reads u (by omega)).run clean.1 (.inl u.isLt) safe (by omega) a

def Streams (w : Words) (p : Position) (d : Decoded) : Prop :=
  Reads w 19 p.ball ∧ ∀ u : Fin 16, Reads w u.val (bytes (stream d.rho u) (3*336))

variable {w a : Words} {x : Signed} {p : Position} {d : Decoded}

theorem Streams.run (r : Streams w p d) (sz : w.size = 43026)
    {e s k : Nat} (h : Safe e s k) (he : 16 ≤ e) (ne : e ≠ 19) (gap : s+k ≤ 18 ∨ 20 ≤ s)
    (b : Array UInt8) : Streams (sponge w e s k b).1 p d :=
  ⟨r.1.run sz (.inr rfl) h (by omega) b, fun u => (r.2 u).run sz (.inl u.isLt) h (by omega) b⟩

theorem recorded (rv : RecordValues x w p d) : Clean w ∧ Streams w p d := by
  obtain ⟨v,eq,ball,word,_⟩ := rv.words
  rw [matrix_fold] at eq
  obtain ⟨clean,reads⟩ := matrix_stored d.rho (rho_len rv.fips) 16 le_rfl _ eq
  have ch : d.challenge.data.size < rate 19 := by
    change d.challenge.size < 136
    rw [rv.fips.ch,ByteArray.size_extract,show (sig x).size = 2420 from x.sig.size_toArray]; decide
  let t := sponge v 19 18 2 d.challenge.data
  have c := clean.run (show Safe 19 18 2 by unfold Safe; decide) d.challenge.data
  have r : Streams t.1 p d := by
    refine ⟨?_,fun i => (reads i i.isLt).run clean.1 (.inl i.isLt) (by unfold Safe; decide)
      (by omega) d.challenge.data⟩
    rw [ball]; exact read_new (w:=v) clean.1 (.inr rfl) ch
  let y := sponge t.1 16 0 10 x.pk.toArray
  let m := y.2.extract 0 64 ++ #[0,0] ++ x.msg.toArray
  let z := sponge y.1 17 10 1 m
  let last := z.2.extract 0 64 ++ p.digits
  have a1 : Safe 16 0 10 := by unfold Safe; decide
  have a2 : Safe 17 10 1 := by unfold Safe; decide
  have a3 : Safe 18 11 7 := by unfold Safe; decide
  have c1 : Clean y.1 := c.run a1 x.pk.toArray
  have c2 : Clean z.1 := c1.run a2 m
  have r1 : Streams y.1 p d := r.run c.1 a1 le_rfl (by decide) (by decide) x.pk.toArray
  have r2 : Streams z.1 p d := r1.run c1.1 a2 (by decide) (by decide) (by decide) m
  rw [word]
  exact ⟨c2.run a3 last,r2.run c2.1 a3 (by decide) (by decide) (by decide) last⟩

structure Stored (x : Signed) (p : Position) (d : Decoded) (a : Words) : Prop where
  size : a.size = 43026
  samples : Streams a p d
  read : ∀ (z : Zone) c, c < z.cols → ∀ j, j < z.rows →
    atBit a (z.base+z.rows*c+j) = z.data x p d c j

theorem stored (h : Memory x p d w a (fun _ => True)) (r : Streams w p d) :
    Stored x p d a := by
  have low {u b j i : Nat} (hu : Sampler u) (hb : b < span u) (hj : j < rate u) (hi : i < 8) :
      atBit a (sampleBit u b j i) = atBit w (sampleBit u b j i) := by
    have := sampleBound hu hb hj
    exact h.low _ (by unfold sampleBit; omega)
  exact ⟨h.size,⟨r.1.copy (fun _ hb _ hj _ hi => low (.inr rfl) hb hj hi),fun u =>
    (r.2 u).copy (fun _ hb _ hj _ hi => low (.inl u.isLt) hb hj hi)⟩,
    fun z c hc j hj => (h.read z c hc j hj).resolve_left (fun e => e.2 trivial)⟩

theorem Stored.tree (r : Stored x p d a) {e s k : Nat} (h : Safe e s k)
    (he : 20 ≤ e) (hs : 20 ≤ s) (b : Array UInt8) : Stored x p d (sponge a e s k b).1 := by
  obtain ⟨sz,keep⟩ := sponge_keep r.size h b
  refine ⟨sz,r.samples.run r.size h (by omega) (by omega) (.inr hs) b,?_⟩
  intro z c hc j hj
  have lim := z.bounds
  have lt : z.base+z.rows*c+j < z.limit := in_stripe hc hj
  rw [← r.read z c hc j hj,atBit,atBit,keep _ (by omega) (high_clear h (by omega))]

end MldsaGkr.Prover.Pack
