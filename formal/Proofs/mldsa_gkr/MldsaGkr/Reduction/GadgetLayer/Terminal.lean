import MldsaGkr.Reduction.GadgetLayer.Wiring

namespace MldsaGkr.Reduction.GadgetLayer
open Finset TerminalDraw FixedProjection
noncomputable section
variable {E : Type*} [Field E] {k n : ℕ}

def instanceIndex (k : ℕ) : Pack k × Lane ≃ Bits (4+k) :=
  (Equiv.prodComm ..).trans <| ((Equiv.prodCongr (address 4).symm (address k).symm).trans
    (Fin.appendEquiv 4 k))

def table (B : Predecessor k n) : Table E (4+k) (Nat.clog 2 n) := fun b j =>
  let vi := (instanceIndex k).symm b
  bitE (readRow (B vi.1 vi.2) (address _ j).val)

def initial (r : Fin ((4+k)+Nat.clog 2 n) → E) (value : E) : Claim E k n :=
  let ri := fun i => r (Fin.castAdd (Nat.clog 2 n) i)
  let rc := fun j => r (Fin.natAdd (4+k) j)
  let h := Nat.le_pow_clog (b := 2) (by decide) n
  ⟨value, fun j => ri (Fin.natAdd 4 j),
    fun i => weight (fun j => ri (Fin.castAdd k j)) ((address 4).symm i),
    fun j => weight rc ((address _).symm (Fin.castLE h j))⟩

theorem initial_eval (B : Predecessor k n) (r : Fin ((4+k)+Nat.clog 2 n) → E) (c : E) :
    MvPolynomial.eval r (mle (table B)) = (initial r c).trueValue B := by
  rw [eval_mle]
  let d := Nat.clog 2 n
  let h := Nat.le_pow_clog (b := 2) (by decide) n
  let e : Fin n → Bits d := fun j => (address d).symm (Fin.castLE h j)
  have inj : Function.Injective e := (address d).symm.injective.comp (Fin.castLE_injective h)
  symm
  apply Fintype.sum_of_injective e inj
  · intro j hj
    have out : ¬(address d j).val < n := by
      intro lt
      apply hj
      exact ⟨⟨_,lt⟩,(address d).symm_apply_apply j⟩
    simp [table, readRow, d, out] at *
  · intro j
    rw [← (instanceIndex k).sum_comp, Fintype.sum_prod_type]
    simp only [initial, column, table, Equiv.symm_apply_apply, e, readRow, mul_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro i _
    rw [lane_pack_weight]
    simp only [instanceIndex, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply,
      Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
    rw [show packEq (fun j => r ((j.natAdd 4).castAdd d)) v =
        weight (fun j => r ((j.natAdd 4).castAdd d)) ((address k).symm v) by
          simpa using pack_eq_weight (fun j => r ((j.natAdd 4).castAdd d)) ((address k).symm v)]
    dsimp [d, h, Prod.map]
    simp only [Equiv.apply_symm_apply, Fin.val_castLE, j.isLt, dite_true]
    ac_rfl

end
end MldsaGkr.Reduction.GadgetLayer
