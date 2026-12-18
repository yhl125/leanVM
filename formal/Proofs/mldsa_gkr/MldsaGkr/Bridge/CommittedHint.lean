import MldsaGkr.Bridge.CommittedHint.Rows

namespace MldsaGkr.Bridge.CommittedHint
open MldsaGkr.Rows MldsaGkr.Lattice MLDSA.Spec Records HintProduct

private theorem portWidths (c pub : Nat → Bool) :
    let ps := ((HintDecode c pub).read c 48).2
    (port "poly" ps).length = 2 ∧ (port "y" ps).length = 8 := by cbv

theorem portBounds (c pub : Nat → Bool) :
    let ps := ((HintDecode c pub).read c 48).2
    value (port "poly" ps) < k ∧ value (port "y" ps) < n := by
  let ps := ((HintDecode c pub).read c 48).2
  have widths := portWidths c pub
  have poly := value_lt (port "poly" ps)
  have y := value_lt (port "y" ps)
  rw [widths.1] at poly
  rw [widths.2] at y
  exact ⟨poly, y⟩

variable {P : Nat} (g : Stack P) (i : Fin P)

/-- Include exactly the HintDecode leaves whose public mask and private gate are both set. -/
def hdWords := (hdCells (tag g i)).map (word i)

def rdRows : CommittedRounding := fun r j => StageZero.rdRow g i (rowAddr r j)

/-- Rounding's public tuple fields are the high two and low eight bits of its row. -/
def rdWords := (rdCells (rdRows g i)).map (word i)

def ExactProduct {P : Nat} (g : Stack P) :=
  words (fun q => hdCells (tag g q)) = words (fun q => rdCells (rdRows g q))

/-- Conditional the batch verification conclusion hint component on every physical position, including padding. -/
theorem hint_of_rows (g : Stack P) (i : Fin P)
    (rows : RowWiring g i) (product : ExactProduct g) :
    ∃ h : Hint, HintBitUnpack ((readField g i .sig).extract 2336 2420) = some h ∧
      ∀ (r : Fin k) (j : Fin n),
        (StageZero.rdRow g i (rowAddr r j)).getLsbD 23 = h[r][j.val] ∧
        (h[r][j.val] = true ↔ ∃ s, tag g i s = some (r.val, j.val)) := by
  exact hint_product i (raw g i) (tag g) (rdRows g) (raw_hint g i).1
    (endpoint_accepts rows) (slot_accepts rows) product

end MldsaGkr.Bridge.CommittedHint
