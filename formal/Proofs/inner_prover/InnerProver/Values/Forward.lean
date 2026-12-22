import InnerProver.Values.Model
import InnerProver.Values.Loops

set_option maxRecDepth 16000
namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs

def vals (p : Rq) := p.toArray.map ZMod.val
def packed (b : Butterfly) := b.quotient + (b.ep.toNat <<< 24) + (b.em.toNat <<< 25)
def flags (p : Rq) (h : Fin 8) (j : Fin 128) :=
  packed (atRow (stages p h.castSucc) h j)

def trace (p : Rq) : Transform :=
  ⟨Array.ofFn fun i => (stages p i).toArray, Array.ofFn fun h => Array.ofFn (flags p h)⟩

theorem vals_get (p : Rq) (f : Fin 256) : (vals p)[f.val]! = (p.get f).val := by
  unfold vals
  rw [getElem!_pos _ _ (by simp [n]), Array.getElem_map]; rfl

theorem trace_layer (p : Rq) (i : Fin 9) : (trace p).layers[i.val]! = (stages p i).toArray := by
  simp [trace, getElem!_pos]

theorem layer_get (w : Layer) (i : Fin 256) : w.toArray[i.val]! = w.get i := by
  rw [getElem!_pos _ _ (by simp)]; rfl

theorem trace_last (p : Rq) (f : Fin 256) : ((trace p).layers[8]!)[f.val]! = frequency p f := by
  change ((trace p).layers[(8 : Fin 9).val]!)[f.val]! = _
  rw [trace_layer p 8, layer_get]; exact Eq.refl (frequency p f)

theorem full_stage (p : Rq) : (stages p 8).toArray = vals (ev p) := by
  apply array_eq (by simp [vals,n])
  intro i hi
  let f : Fin 256 := ⟨i, by simpa using hi⟩
  refine (layer_get (stages p 8) f).trans (Eq.trans ?_ (vals_get (ev p) f).symm)
  rw [← frequency_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (show frequency p f < q from stage_bound ..)]
  exact Eq.refl (frequency p f)

theorem zeta_val (h : Fin 8) (j : Fin 128) :
    zetas[2^h.val+j.val/half h]! = zeta h j := by
  have bound : 2^h.val+j.val/half h < 256 := by revert h j; decide +kernel
  rw [zetas, getElem!_pos _ _ (by simpa using bound), Array.getElem_ofFn]
  change (Schedule.groupRoot h (j.val/half h)).val = _
  rw [← Schedule.slot_eq]
  rw [show twiddle h j = (zeta h j : ℤ) by unfold twiddle zeta slot; rfl]
  rw [Int.cast_natCast, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Gadget.Netlist.Butterfly.publicTwiddle false (slot h j)).z.isLt

theorem addrLo (h : Fin 8) (j : Fin 128) :
    (address h j false).val = 2*half h*(j.val/half h)+j.val%half h := rfl

theorem addrHi (h : Fin 8) (j : Fin 128) :
    (address h j true).val = (address h j false).val+half h := by
  simp [address]; omega

theorem addr_all (h : Fin 8) (f : Fin 256) :
    address h (ordinal h f) (Schedule.upper h f) = f := by
  revert h f; decide +kernel

theorem addr_eq (h : Fin 8) (j k : Fin 128) (s t : Bool) :
    (address h j s).val = (address h k t).val ↔ j = k ∧ s = t := by
  constructor
  · intro e
    have u := Fin.ext e
    exact ⟨(route h j s).1.symm.trans (u.symm ▸ (route h k t).1),
      (route h j s).2.symm.trans (u.symm ▸ (route h k t).2)⟩
  · rintro ⟨rfl,rfl⟩; rfl

-- After k updates the first k disjoint pairs contain their final values.
def Sweep (h : Fin 8) (src dst : Layer) (k : Nat) (a : Poly) : Prop :=
  a.size = 256 ∧ ∀ j : Fin 128, ∀ side : Bool,
    a[(address h j side).val]! = (if j.val < k then dst else src).get (address h j side)

theorem sweep_start (h : Fin 8) (src dst : Layer) : Sweep h src dst 0 src.toArray := by
  refine ⟨src.size_toArray, fun j side => ?_⟩
  rw [getElem!_pos _ _ (by simp), ite_eq_right (by omega)]
  rfl

theorem sweep_read {h : Fin 8} {src dst : Layer} {a : Poly} (j : Fin 128)
    (p : Sweep h src dst j.val a) (s : Bool) :
    a[(address h j s).val]! = src.get (address h j s) := by
  rw [p.2, ite_eq_right (lt_irrefl _)]

theorem sweep_step {h : Fin 8} {src dst : Layer} {a : Poly} (j : Fin 128)
    (p : Sweep h src dst j.val a) :
    Sweep h src dst (j.val+1)
      ((a.setIfInBounds (address h j false).val (dst.get (address h j false))).setIfInBounds
      (address h j true).val (dst.get (address h j true))) := by
  refine ⟨by simp [p.1], fun k s => ?_⟩
  rw [set_read _ _ _ _ (by simp [p.1]), set_read _ _ _ _ (by simp [p.1]), p.2]
  simp only [addr_eq]
  by_cases e : j = k
  · subst k; cases s <;> simp
  · simp [e, show k.val < j.val+1 ↔ k.val < j.val by omega]

theorem sweep_done {h : Fin 8} {src dst : Layer} {a : Poly}
    (p : Sweep h src dst 128 a) : a = dst.toArray := by
  apply array_eq (p.1.trans dst.size_toArray.symm)
  intro i hi
  let f : Fin 256 := ⟨i,p.1 ▸ hi⟩
  have e := p.2 (ordinal h f) (Schedule.upper h f)
  rw [addr_all, ite_eq_left (ordinal h f).isLt] at e
  rw [getElem!_pos dst.toArray i (by rw [dst.size_toArray]; exact f.isLt)]
  exact e

private def fStep (h : Nat) (st : Poly × Poly) (j : Nat) :=
  let d := 128 >>> h
  let lo := 2*d*(j/d)+j%d
  let a := st.1[lo]!
  let prod := st.1[lo+d]! * zetas[2^h+j/d]!
  let t := prod % q
  (((st.1.setIfInBounds lo ((a+t)%q)).setIfInBounds (lo+d) ((q+a-t)%q)),
   st.2.push ((prod+a)/q + (((a+t)/q) <<< 24) + ((decide (a<t)).toNat <<< 25)))

private theorem ep_div (a t : Nat) (ha : a < q) (ht : t < q) :
    (a+t)/q = (decide (q ≤ a+t)).toNat := by
  unfold q at *
  by_cases h : 8380417 ≤ a+t <;> simp [h] <;> omega

private theorem layer_eq (p : Rq) (h : Fin 8) :
    (List.range' 0 128).foldl (fStep h) ((stages p h.castSucc).toArray, #[]) =
      ((stages p h.succ).toArray, Array.ofFn (flags p h)) := by
  let src := stages p h.castSucc
  let dst := stages p h.succ
  let P (k : Nat) (s : Poly × Poly) := Sweep h src dst k s.1 ∧ s.2 = tab (flags p h) k
  suffices P 128 ((List.range' 0 128).foldl (fStep h) (src.toArray, #[])) from
    Prod.ext (sweep_done this.1) (this.2.trans (tab_full _))
  apply loop (n := 128) (f := fStep h) 0 (src.toArray, #[]) P
  · exact ⟨sweep_start .., rfl⟩
  intro j st inv
  have next := sweep_step j inv.1
  have lo := sweep_read j inv.1 false
  have hi := sweep_read j inv.1 true
  have out₁ : dst.get (address h j false) = (atRow src h j).plus := stage_out p h j false
  have out₂ : dst.get (address h j true) = (atRow src h j).minus := stage_out p h j true
  rw [out₁, out₂] at next
  have width := (show ∀ h : Fin 8, 128 >>> h.val = half h by decide +kernel) h
  simp only [P, fStep, Nat.zero_add, width, ← addrLo, ← addrHi, lo, hi, zeta_val,
    inv.2, Nat.mul_comm (src.get (address h j true)) (zeta h j)]
  refine ⟨next, ?_⟩
  rw [ep_div _ _ (stage_bound ..) (Nat.mod_lt _ (by decide))]
  exact tab_push (flags p h) j

private def fLayer (st : Array Poly × Array Poly) (h : Nat) :=
  let z := (List.range' 0 128).foldl (fStep h) (st.1[h]!, #[])
  (st.1.push z.1, st.2.push z.2)

private theorem forward_fold (src : Poly) :
    forward src =
      let t := (List.range' 0 8).foldl fLayer (#[src], #[])
      ⟨t.1,t.2⟩ := by
  simp [forward, List.forIn_pure_yield_eq_foldl]
  unfold fLayer fStep
  simp only [Nat.add_mod_mod, and_self, eq_self]

theorem forward_eq (p : Rq) : forward (vals p) = trace p := by
  let layers (s : Fin 9) := (stages p s).toArray
  let aux (h : Fin 8) := Array.ofFn (flags p h)
  let P (k : Nat) (st : Array Poly × Array Poly) :=
    st.1 = tab layers (k+1) ∧ st.2 = tab aux k
  have init : P 0 (#[vals p], #[]) := by
    refine ⟨?_, rfl⟩
    exact tab_push layers 0
  have step (h : Fin 8) (st) (inv : P h.val st) : P (h.val+1) (fLayer st (0+h.val)) := by
    have he : (tab layers (h.val+1))[h.val]! = (stages p h.castSucc).toArray :=
      tab_read layers h.castSucc.isLt (by simp)
    simp only [P, fLayer, Nat.zero_add, inv.1, inv.2, he, layer_eq]
    exact ⟨tab_push layers h.succ, tab_push aux h⟩
  obtain ⟨a,b⟩ := loop (n:=8) (f:=fLayer) 0 _ P init step
  rw [forward_fold]
  exact congrArg₂ Transform.mk (a.trans (tab_full _)) (b.trans (tab_full _))

end MldsaGkr.Prover.Values
