import MldsaGkr.Bridge.MatrixBinding
import MldsaGkr.Bridge.CommittedHint
import MldsaGkr.Bridge.PhysicalGadgets
import MldsaGkr.Bridge.ConstraintWiring.Families

namespace MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Rows MldsaGkr.Lattice MLDSA.Spec MLDSA.Lemmas.ZEncoding
open Records StageZero MatrixRows SignatureHash MatrixBinding

variable {p : Nat} {g : Stack (2^p)} {i : Fin (2^p)}

theorem word_plane (w z : Nat) (hz : z < 64) :
    plane g i (64*w+z) = bit (word (wordView g) i w) z := by
  rw [plane, show (64*w+z)/64 = w by lia, show (64*w+z)%64 = z by lia, local_eq]
  rfl

theorem raw_plane (a t : Nat) (aligned : a%64 = 0) :
    rawBit (wordView g) i a t = plane g i (a+t) := by
  unfold rawBit rawWord
  rw [← word_plane _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  lia

private theorem plane_1024 (base b : Nat) (a : Fin 1024) :
    planeBit g i base b a = plane g i (base+1024*b+a.val) := by
  by_cases h : (base+1024*b+a.val)/64 < 65536 <;> simp [planeBit, plane, localWord, h]

theorem zd_col (j t) :
    zdCol g i j t = rowCol g i .zd (256*j.val+t.val) := by
  funext b
  simp only [zdCol, plane_1024, rowAddr, rowCol, column, columnOffset, Table.base, Table.height]
  congr 2
  lia

theorem rd_col (r j) : (rdRow g i (rowAddr r j)).getLsbD =
    rowCol g i .rd (256*r.val+j.val) := by
  simp only [rdRow, plane_1024, rowAddr, Nat.add_comm j.val]
  rfl

theorem rd_rows_eq : rdRows (wordView g) i = CommittedHint.rdRows g i := by
  funext r j
  simp (disch := lia) only [rdRows, CommittedHint.rdRows, rdRow, plane_1024, rowAddr,
    Nat.add_comm j.val, raw_plane]

theorem sig_plane (t : Fin (8*Field.sig.bytes)) :
    sourceBit g i .sig t = plane g i (524288+t.val) := by
  have ht : t.val < 8*2420 := t.isLt
  have hw : (524288+t.val)/64 < 65536 := by lia
  simp [sourceBit, Records.address, Field.base, plane, localWord, hw]

theorem record_wiring
    (zd : ∀ r < 1024, RowAt g i .zd r) (rd : ∀ r < 1024, RowAt g i .rd r)
    (responseBits : Equations g i .responseBits) (highBits : Equations g i .highBits) (messagePrefix : Equations g i .messagePrefix) :
    ZRows g (PhysicalGadgets.boundary g i) ∧
    (∀ r j, let c := (rdRow g i (rowAddr r j)).getLsbD
      (Rounding c).accepts (wires c 48 141) (fun _ => True)) ∧
    HighBits (wordView g) i ∧ MessagePrefix (wordView g) i := by
  refine ⟨⟨?_, ?_, (PhysicalGadgets.stage_zero_gathers g i).1⟩, ?_, ?_, ?_⟩
  · intro j t b
    rw [zd_col, sig_plane]
    exact responseBits _ _ ⟨by lia, b.isLt⟩
  · intro j t
    dsimp only
    rw [zd_col]
    exact accepts_of_pointwise _ _ (zd _ (by lia))
  · intro r j
    dsimp only
    rw [rd_col]
    exact accepts_of_pointwise _ _ (rd _ (by lia))
  · intro r j b
    rw [raw_plane _ _ (by decide)]
    unfold rdPort
    rw [rd_rows_eq, CommittedHint.rdRows, rd_col r j]
    exact highBits _ _ ⟨by have hr : r.val < 4 := r.isLt; have hj : j.val < 256 := j.isLt; lia, b.isLt⟩
  · intro q hq
    have eq := messagePrefix q 0 ⟨hq,rfl⟩
    by_cases mid : 16 ≤ q ∧ q < 272 <;>
      simpa [Family.pins, mid, WireSource.read, raw_plane _ _ (by decide : 1783296%64=0),
        raw_plane _ _ (by decide : 2396160%64=0)] using eq

end MldsaGkr.Bridge.ConstraintWiring
