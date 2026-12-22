import InnerProver.Values.Arithmetic
import MldsaGkr.Lattice.Core

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice

abbrev Layer := Vector Nat 256

def slot (h : Fin 8) (j : Fin 128) : Fin 1024 := ⟨128*h.val+j.val, by omega⟩
def zeta (h : Fin 8) (j : Fin 128) := (Gadget.Netlist.Butterfly.publicTwiddle false (slot h j)).z.val

def ordinal (h : Fin 8) (f : Fin 256) : Fin 128 :=
  Fin.ofNat 128 ((f.val/(2*half h))*half h + f.val%half h)

theorem route (h : Fin 8) (j : Fin 128) (s : Bool) :
    ordinal h (address h j s) = j ∧ Schedule.upper h (address h j s) = s := by
  revert h j s; decide +kernel

def atRow (w : Layer) (h : Fin 8) (j : Fin 128) :=
  butterfly (zeta h j) (w.get (address h j false)) (w.get (address h j true))

def nextLayer (w : Layer) (h : Fin 8) : Layer := Vector.ofFn fun f =>
  let v := atRow w h (ordinal h f)
  if Schedule.upper h f then v.minus else v.plus

def stages (p : Rq) : Fin 9 → Layer :=
  Fin.induction (p.map ZMod.val) fun h prev => nextLayer prev h

theorem stage_zero (p : Rq) (i : Fin 256) : (stages p 0).get i = (p.get i).val :=
  Vector.getElem_map ZMod.val i.isLt

theorem stage_out (p : Rq) (h : Fin 8) (j : Fin 128) (s : Bool) :
    ((stages p h.succ).get (address h j s)) =
      (if s then (atRow (stages p h.castSucc) h j).minus else (atRow (stages p h.castSucc) h j).plus) := by
  change (Vector.ofFn _)[(address h j s).val] = _
  simp only [Vector.getElem_ofFn, (route h j s).1, (route h j s).2]
  rfl

theorem stage_bound (p : Rq) (s : Fin 9) (f : Fin 256) : (stages p s).get f < q := by
  induction s using Fin.induction generalizing f with
  | zero =>
    change (p.map ZMod.val)[f.val] < q
    rw [Vector.getElem_map]; exact ZMod.val_lt _
  | succ h ih =>
    let w := stages p h.castSucc
    let j := ordinal h f
    have ok := butterfly_step (ζ := zeta h j) (Gadget.Netlist.Butterfly.publicTwiddle false (slot h j)).z.isLt
      (ih (address h j false)) (ih (address h j true))
    change (Vector.ofFn _)[f.val] < q
    rw [Vector.getElem_ofFn]
    split <;> first | exact ok.2.2.1 | exact ok.2.1

/-- Any source polynomial, with all eight actual layers and their scheduled words. -/
theorem butterfly_ok (p : Rq) (h : Fin 8) (j : Fin 128) :
    let w := stages p h.castSucc
    let v := atRow w h j
    v.OK (zeta h j) (w.get (address h j false)) (w.get (address h j true)) ∧
    (stages p h.succ).get (address h j false) = v.plus ∧
    (stages p h.succ).get (address h j true) = v.minus :=
  ⟨butterfly_step (Gadget.Netlist.Butterfly.publicTwiddle false (slot h j)).z.isLt
    (stage_bound ..) (stage_bound ..), stage_out p h j false, stage_out p h j true⟩

def frequency (p : Rq) (f : Fin 256) := (stages p 8).get f

set_option maxRecDepth 16000 in
theorem frequency_eq (p : Rq) (f : Fin 256) : (frequency p f : Zq) = (ev p).get f := by
  let W : Trace := fun s i => (stages p s).get i
  let v := fun h j => atRow (stages p h.castSucc) h j
  have residuals : Residuals W (fun h j => (v h j).quotient)
      (fun h j => (v h j).ep.toNat) (fun h j => (v h j).em.toNat) := by
    intro h j
    obtain ⟨ok, plus, minus⟩ := butterfly_ok p h j
    obtain ⟨_,_,_,_,_,_,_,_,m,t⟩ := ok
    simp only [W, v, plus, minus, show twiddle h j = (zeta h j : ℤ) by unfold twiddle zeta slot; rfl]
    change (zeta h j : ℤ)*_+_-_ = _ at m
    constructor
    · exact sub_eq_zero.mpr m
    · rw [sub_mul] at t; omega
  have final := forward_network _ _ _ _ residuals f
  have seed (i : Fin 256) : (W 0 i : Zq) = p.get i := by
    change (((((p.map ZMod.val)[i.val] : Nat) : ℤ)) : Zq) = _
    rw [Int.cast_natCast, Vector.getElem_map, ZMod.natCast_zmod_val]; rfl
  rw [ev_get, ← funext seed]
  change (((stages p 8).get f : Nat) : Zq) = _
  simpa only [W, Int.cast_natCast] using final

theorem inverse_ok (y : Rq) (f : Fin 256) :
    ((coefficientsFromSamples y).get f).val < q ∧
    frequency (coefficientsFromSamples y) f = (y.get f).val := by
  refine ⟨ZMod.val_lt _, ?_⟩
  have eq := frequency_eq (coefficientsFromSamples y) f
  rw [(ev_inverse y).1] at eq
  have hv := congrArg ZMod.val eq
  change ((frequency (coefficientsFromSamples y) f : Zq).val) = _ at hv
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show frequency (coefficientsFromSamples y) f < q from stage_bound _ 8 f)] at hv
  exact hv

end MldsaGkr.Prover.Values
