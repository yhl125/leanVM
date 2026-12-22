import InnerProver.Root.Views
import MldsaGkr.Proof.Protocol.Product

namespace MldsaGkr.Prover.PackedEq
open Bridge Bridge.Records Bridge.PhysicalProducts Bridge.MatrixBinding
open MLDSA.Lemmas.ZEncoding Reduction.ProductTreeStep.Physical

private theorem parity_eq {c d : Nat → Bool} (same : ∀ j < 80, c j = d j)
    (b w : Nat) (v : Bool) (hw : b+w ≤ 80) : parity c b w v = parity d b w v := by
  have e : (List.range w).map (fun j => c (b+j)) = (List.range w).map (fun j => d (b+j)) := by
    apply List.map_congr_left
    intro j hj
    exact same _ (by rw [List.mem_range] at hj; omega)
  simpa only [List.foldl_map, parity] using congrArg (List.foldl (· ^^ ·) v) e

variable {p : Nat} {g a : Stack (2^p)} (h : PackedEq g a)
include h

/-- The bounds cover the entire allocated row range, before the activity test. -/
theorem emit_eq (i : Fin (2^p)) (t : Table) (u : Nat) (hu : u < t.size) :
    emit g i t u = emit a i t u := by
  unfold emit
  split
  case isFalse => rfl
  cases t with
  | xa =>
    have c (j : Nat) (hj : j < 65) : xaBit g i u j = xaBit a i u j :=
      h.column_eq i .xa u j hu hj
    dsimp only
    rw [c 55 (by decide), bitValue_congr 23 (fun j hj => c j (by omega)),
      bitValue_congr 8 (fun j hj => c (23+j) (by omega))]
  | sc =>
    have c (j : Nat) (hj : j < 41) :
        BallChoices.scCol (wordView g) i u j = BallChoices.scCol (wordView a) i u j := by
      simp (disch := omega) only [BallChoices.scCol, ConstraintWiring.raw_plane]
      exact h.column_eq i .sc u j hu hj
    dsimp only
    rw [c 34 (by decide), bitValue_congr 8 (fun j hj => c j (by omega)),
      bitValue_congr 6 (fun j hj => c (8+j) (by omega))]
  | hd =>
    have c (j : Nat) (hj : j < 80) : hdBit g i u j = hdBit a i u j := by
      change u < 128 at hu
      unfold hdBit
      split <;> exact h.plane_eq i _ (by omega)
    dsimp only [hdPoly]
    rw [parity_eq c 72 8 false (by decide), parity_eq c 48 24 true (by decide),
      parity_eq c 56 8 true (by decide), bitValue_congr 8 (fun j hj => c (32+j) (by omega))]
  | ah =>
    dsimp only
    rw [bitValue_congr (f := ahBit g i u) (g := ahBit a i u) 23 (fun j hj => h.column_eq i .ah u j hu hj)]
  | sj =>
    have c : BallChoices.sjIndex (wordView g) i u = BallChoices.sjIndex (wordView a) i u := by
      apply bitValue_congr
      intro j hj
      simp (disch := omega) only [BallChoices.sjCol, ConstraintWiring.raw_plane]
      exact h.column_eq i .sj u j hu (by change _ < 11; omega)
    dsimp only
    rw [c]
  | rd =>
    dsimp only
    rw [h.plane_eq i _ (by change u < 1024 at hu; omega)]

theorem entries_eq (t : Table) : entries g t = entries a t := by
  unfold entries
  congr 1
  funext i
  exact List.map_congr_left fun u hu => h.emit_eq i t u (List.mem_range.mp hu)

theorem words_eq (t : Table) : words g t = words a t := by
  have eq (s : Stack (2^p)) : words s t = ↑((entries s t).filterMap id) := by
    simp [words, entries, List.filterMap_flatMap, List.filterMap_map]
  rw [eq, eq, h.entries_eq]

theorem leafTable_eq (β : LeanVM.Parameters.E) (t : Table) :
    Proof.Protocol.leafTable g β t = Proof.Protocol.leafTable a β t := by
  unfold Proof.Protocol.leafTable leaves
  rw [h.entries_eq]

end MldsaGkr.Prover.PackedEq
