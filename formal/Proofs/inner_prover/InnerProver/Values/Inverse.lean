import InnerProver.Values.Forward

set_option maxRecDepth 12000
namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs

-- The descending table index pairs a forward root with its negated inverse.
set_option maxHeartbeats 900000 in
private theorem rev_exp (h : Fin 8) (j : Fin 128) :
    2^(h.val+1) - j.val/half h - 1 < 256 ∧
    BitRev8 (2^h.val+j.val/half h) + BitRev8 (2^(h.val+1)-j.val/half h-1) = 256 := by
  revert h j; decide +kernel

private theorem negroot (h : Fin 8) (j : Fin 128) :
    (zeta h j : Zq) * (zetas[2^(h.val+1)-j.val/half h-1]! : Zq) = -1 := by
  obtain ⟨b,ex⟩ := rev_exp h j
  have root : (zeta h j : Zq) = Schedule.groupRoot h (j.val/half h) := by
    rw [← Schedule.slot_eq, show twiddle h j = (zeta h j : ℤ) by unfold twiddle zeta slot; rfl,
      Int.cast_natCast]
  rw [root, zetas, getElem!_pos _ _ (by simpa using b), Array.getElem_ofFn, ZMod.natCast_zmod_val]
  unfold Schedule.groupRoot
  rw [← pow_add, ex]
  decide +kernel

private def scaled (w : Layer) (s : Zq) : Layer :=
  Vector.ofFn fun i => (s * (w.get i : Zq)).val

private theorem get_scaled (w : Layer) (s : Zq) (i : Fin 256) :
    (scaled w s).get i = (s * (w.get i : Zq)).val := Vector.getElem_ofFn i.isLt

private theorem inv_arith (z t a b : Nat) (s : Zq) (ht : (z : Zq) * t = -1) :
    let v := butterfly z a b
    let x := (s * (v.plus : Zq)).val
    let y := (s * (v.minus : Zq)).val
    (x+y)%q = (s*2*(a : Zq)).val ∧
    (q+y-x)*t%q = (s*2*(b : Zq)).val := by
  have plus : ((butterfly z a b).plus : Zq) = (a : Zq) + z*b := by
    simp only [butterfly, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  have minus : ((butterfly z a b).minus : Zq) = (a : Zq) - z*b := by
    have he : z*b%q ≤ q+a := by have := Nat.mod_lt (z*b) (show q > 0 by decide); omega
    simp only [butterfly, ZMod.natCast_mod, Nat.cast_sub he, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_add]
  dsimp only
  rw [plus, minus]
  constructor
  · rw [← ZMod.val_add]
    congr 1; ring
  · rw [← ZMod.val_natCast]
    have he : (s*((a:Zq)+(z:Zq)*(b:Zq))).val ≤ q + (s*((a:Zq)-(z:Zq)*(b:Zq))).val := by
      have := ZMod.val_lt (s*((a:Zq)+(z:Zq)*(b:Zq))); omega
    rw [Nat.cast_mul, Nat.cast_sub he, Nat.cast_add, ZMod.natCast_self, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    congr 1
    calc
      _ = -(s * 2 * (b:Zq)) * ((z:Zq)*(t:Zq)) := by ring
      _ = _ := by rw [ht]; ring

private def invStep (d z : Nat) (a : Poly) (lo : Nat) : Poly :=
  (a.setIfInBounds lo ((a[lo]!+a[lo+d]!)%q)).setIfInBounds (lo+d)
    ((q+a[lo+d]!-a[lo]!)*z%q)

private theorem inv_one (p : Rq) (h : Fin 8) (s : Zq) (a : Poly) (j : Fin 128)
    (hs : Sweep h (scaled (stages p h.succ) s) (scaled (stages p h.castSucc) (s*2)) j.val a) :
    Sweep h (scaled (stages p h.succ) s) (scaled (stages p h.castSucc) (s*2)) (j.val+1)
      (invStep (half h) zetas[2^(h.val+1)-j.val/half h-1]! a (address h j false).val) := by
  have next := sweep_step j hs
  obtain ⟨plus, minus⟩ := inv_arith _ _
    ((stages p h.castSucc).get (address h j false))
    ((stages p h.castSucc).get (address h j true)) s (negroot h j)
  simp only [invStep, ← addrHi, sweep_read j hs, get_scaled, stage_out, Bool.false_eq_true,
    ↓reduceIte, atRow, plus, minus]
  simp only [get_scaled] at next
  exact next

private def invBlock (d : Nat) (x : Poly × Nat) (b : Nat) :=
  ((List.range' (b*2*d) d).foldl (invStep d zetas[x.2-1]!) x.1, x.2-1)

private theorem inv_block (p : Rq) (h : Fin 8) (s : Zq) (a : Poly)
    (b : Fin (128/half h)) :
    let src := scaled (stages p h.succ) s
    let dst := scaled (stages p h.castSucc) (s*2)
    Sweep h src dst (b.val*half h) a →
    Sweep h src dst ((b.val+1)*half h)
      ((List.range' (b.val*2*half h) (half h)).foldl
        (invStep (half h) zetas[2^(h.val+1)-b.val-1]!) a) := by
  intro src dst p0
  rw [Nat.add_mul, one_mul]
  apply loop (n:=half h) (a:=b.val*2*half h) (u:=a)
    (P:=fun k x => Sweep h src dst (b.val*half h+k) x)
  · exact p0
  intro k x hx
  have bound := Nat.mul_le_of_le_div (half h) (b.val+1) 128 b.isLt
  rw [Nat.add_mul,one_mul] at bound
  let j : Fin 128 := ⟨b.val*half h+k.val, by omega⟩
  have div : j.val / half h = b.val := by
    simp [j, Nat.mul_comm b.val (half h), Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt), Nat.div_eq_of_lt k.isLt]
  have addr : (address h j false).val = b.val*2*half h+k.val := by
    rw [addrLo,div]
    simp [j, Nat.mod_eq_of_lt k.isLt]; ring
  have step := inv_one p h s x j hx
  rw [div,addr] at step
  exact step

private def iLayer (st : Poly × Nat) (k : Nat) :=
  (List.range' 0 (128/2^k)).foldl (invBlock (2^k)) st

private theorem iLayer_eq (p : Rq) (h : Fin 8) (s : Zq) :
    (List.range' 0 (128/half h)).foldl (invBlock (half h))
      ((scaled (stages p h.succ) s).toArray, 2^(h.val+1)) =
      ((scaled (stages p h.castSucc) (s*2)).toArray, 2^h.val) := by
  let src := scaled (stages p h.succ) s
  let dst := scaled (stages p h.castSucc) (s*2)
  let P (k : Nat) (x : Poly × Nat) :=
    Sweep h src dst (k*half h) x.1 ∧ x.2 = 2^(h.val+1)-k
  have init : P 0 (src.toArray,2^(h.val+1)) := by
    simp only [P, zero_mul, Nat.sub_zero]; exact ⟨sweep_start ..,trivial⟩
  have step (b : Fin (128/half h)) (x) (hx : P b.val x) :
      P (b.val+1) (invBlock (half h) x (0+b.val)) := by
    simp only [P, invBlock, hx.2, Nat.zero_add]
    exact ⟨inv_block p h s x.1 b hx.1, Nat.sub_sub ..⟩
  obtain ⟨sw,idx⟩ := loop (n:=128/half h) (f:=invBlock (half h)) 0 _ P init step
  rw [(show ∀ h : Fin 8, 128/half h * half h = 128 by decide +kernel) h] at sw
  exact Prod.ext (sweep_done sw) (idx.trans
    ((show ∀ h : Fin 8, 2^(h.val+1)-128/half h = 2^h.val by decide +kernel) h))

private def revLayer (p : Rq) (i : Nat) :=
  ((scaled (stages p (Fin.ofNat 9 (8-i))) (2^i)).toArray, (2^(8-i) : Nat))

private theorem walk (p : Rq) :
    (List.range' 0 8).foldl iLayer (revLayer p 0) = revLayer p 8 := by
  apply loop (n:=8) (f:=iLayer) 0 (revLayer p 0) (fun i x => x = revLayer p i) rfl
  intro i st est
  let h : Fin 8 := ⟨7-i.val,by omega⟩
  have before : Fin.ofNat 9 (8-i.val) = h.succ := by
    apply Fin.ext; simp [h, Fin.ofNat]; omega
  have after : Fin.ofNat 9 (8-(i.val+1)) = h.castSucc := by
    apply Fin.ext; simp [h, Fin.ofNat]; omega
  have width : 2^i.val = half h := by rw [half, show 7-h.val = i.val by dsimp [h]; omega]
  rw [est, Nat.zero_add, iLayer, width, revLayer, revLayer, before, after, pow_succ,
    show 8-i.val = h.val+1 by dsimp [h]; omega,
    show 8-(i.val+1) = h.val by dsimp [h]; omega]
  exact iLayer_eq p h _

private theorem inverse_fold (a : Poly) : inverse a =
    ((List.range' 0 8).foldl iLayer (a,256)).1.map (fun x => x*8347681%q) := by
  simp [inverse, List.forIn_pure_yield_eq_foldl]
  unfold iLayer invBlock invStep
  rfl

theorem inverse_eq (p : Rq) : inverse (vals (ev p)) = vals p := by
  have start : revLayer p 0 = (vals (ev p),256) := by
    refine Prod.ext (Eq.trans ?_ (full_stage p)) rfl
    change (scaled (stages p 8) (2^0)).toArray = _
    apply array_eq (by simp)
    intro i hi
    let f : Fin 256 := ⟨i,by simpa using hi⟩
    refine (layer_get _ f).trans (Eq.trans ?_ (layer_get _ f).symm)
    rw [get_scaled, pow_zero, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (stage_bound ..)]
  rw [inverse_fold, ← start, walk]
  change (scaled (stages p 0) (2^8)).toArray.map _ = _
  apply array_eq (by simp [vals,n])
  intro i hi
  let f : Fin 256 := ⟨i,by simpa using hi⟩
  refine Eq.trans ?_ (vals_get p f).symm
  rw [getElem!_pos _ i hi, Array.getElem_map]
  change ((scaled (stages p 0) (2^8)).get f)*8347681%q = _
  rw [get_scaled,stage_zero,ZMod.natCast_zmod_val]
  have inv : (2:Zq)^8 * 8347681 = 1 := by decide +kernel
  have scale : (8347681:Zq).val = 8347681 := by decide +kernel
  rw [← scale, ← ZMod.val_mul, mul_right_comm, inv, one_mul]

end MldsaGkr.Prover.Values
