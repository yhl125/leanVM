import MldsaGkr.Bridge.ConstraintWiring.Sampler

namespace MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Rows Records MatrixRows CommittedHint

variable {P : Nat} {g : Stack P} {i : Fin P}

private theorem sig_byte (j : Fin Field.sig.bytes) (b : Fin 8) :
    (sourceByte g i .sig j).toNat.testBit b.val = plane g i (524288+(8*j.val+b.val)) := by
  have hj : j.val < 2420 := j.isLt
  have hw : (524288+(8*j.val+b.val))/64 < 65536 := by lia
  change ((g (address i .sig ⟨8*j.val,_⟩)).extractLsb' _ 8).getLsbD b.val = _
  simp only [BitVec.getLsbD_extractLsb', b.isLt, decide_true, Bool.true_and,
    address, Field.base, plane, localWord, hw, ↓reduceDIte]
  have wordEq : (524288+8*j.val)/64 = (524288+(8*j.val+b.val))/64 := by lia
  have bitEq : (524288+8*j.val)%64+b.val = (524288+(8*j.val+b.val))%64 := by lia
  simp only [wordEq, bitEq]

private theorem hd_pub (s : Fin 128) : slotPublic s = publicBit .hd s.val := by
  funext b
  simp [slotPublic, publicBit, Nat.mod_eq_of_lt (by lia : s.val < 256)]

theorem hint_rows (he : RowAt g i .he 0) (hd : ∀ r < 128, RowAt g i .hd r)
    (hintIndex : Equations g i .hintIndex) (hintEndpoint : Equations g i .hintEndpoint) : CommittedHint.RowWiring g i := by
  have hc (s : Fin 128) : hdCol g i s = rowCol g i .hd s.val := by
    funext b
    by_cases h : b < 32 <;> simp [hdCol, heCol, rowCol, column, columnOffset, h, Table.base, Table.height]
  constructor
  · exact accepts_of_pointwise _ _ he
  · intro s
    dsimp only
    rw [hc, hd_pub]
    exact accepts_of_pointwise _ _ (hd _ s.isLt)
  · intro e b
    rw [sig_byte]
    simpa [Family.pins, WireSource.read, columnOffset, Table.base, Table.height, heCol] using
      hintEndpoint e.val b.val ⟨e.isLt,b.isLt⟩
  · intro s hs b
    constructor
    · rw [sig_byte]
      have eq := hintIndex s.val b.val ⟨by lia, by lia, b.isLt⟩
      simpa [Family.pins, show s.val < 128 from s.isLt, WireSource.read, hdCol, columnOffset,
        Table.base, Table.height] using eq
    · have eq := hintIndex (128+s.val) b.val ⟨by lia, by lia, b.isLt⟩
      by_cases zero : s.val = 0 <;>
        simp [Family.pins, show ¬128+s.val < 128 by lia, WireSource.read, columnOffset, hdCol,
          Table.base, Table.height, zero, show ¬40+b.val < 32 by lia, show 128+s.val-129 = s.val-1 by lia] at eq ⊢ <;> exact eq

end MldsaGkr.Bridge.ConstraintWiring
