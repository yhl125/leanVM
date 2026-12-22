import InnerProver.Root.Gadgets
import InnerProver.Root.Rows
import InnerProver.Root.Products
import InnerProver.Root.Keccak

namespace MldsaGkr.Prover
open Root
open Bridge.InnerRelation (BFTables PWTable)
open Bridge.BatchConclusion (reindex)

private theorem reindex_back {P Q : Nat} (e : P = Q) (g : Bridge.Records.Stack P) :
    reindex e (reindex e.symm g) = g := by
  subst Q
  rfl

/-- Drop the two size casts at the interface to the physical reductions. -/
theorem good_views (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g) :
    BFTables g ∧ PWTable g ∧ (∀ i t, Bridge.ConstraintWiring.CubeRows g i t) ∧
    (∀ i f, Bridge.ConstraintWiring.Equations g i f) ∧ Reduction.ProductShift.TaggedEqual g ∧
    Bridge.PhysicalKeccak.Equations (shape n) (sized n g) D := by
  obtain ⟨bf, pw, cubes, pins, matrix, ball, hint, keccak⟩ := hg.2
  have eq : reindex (shape n).pow_depth (sized n g) = g := reindex_back _ g
  rw [eq] at bf pw cubes pins matrix ball hint
  exact ⟨bf, pw, cubes, pins, ⟨matrix, ball, hint⟩, keccak⟩

theorem canonical_good (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g) :
    Good n D (canonical n g) := by
  have hs : PackedEq (sized n (canonical n g)) (sized n g) := (canonical_eq n g).reindex _
  have h := hs.reindex (shape n).pow_depth
  refine ⟨hg.1, ⟨?_, ?_, fun i t => h.cubes i t (hg.2.cubes i t),
    fun i f => h.pins i f (hg.2.pins i f),
    ?_, ?_, ?_, hs.keccak D hg.2.keccak⟩⟩
  · unfold BFTables
    rw [h.bfRows_eq]
    exact hg.2.bf
  · unfold PWTable
    rw [h.pwRows_eq]
    exact hg.2.pw
  · exact (h.words_eq .xa).trans (hg.2.matrix.trans (h.words_eq .ah).symm)
  · exact (h.words_eq .sc).trans (hg.2.ball.trans (h.words_eq .sj).symm)
  · exact (h.words_eq .hd).trans (hg.2.hint.trans (h.words_eq .rd).symm)

end MldsaGkr.Prover
