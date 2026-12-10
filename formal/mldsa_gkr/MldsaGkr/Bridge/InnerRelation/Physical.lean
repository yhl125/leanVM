import MldsaGkr.Bridge.BatchConclusion
import MldsaGkr.Bridge.PhysicalKeccak
import MldsaGkr.Bridge.InnerRelation.Terminals
import MldsaGkr.Bridge.ConstraintWiring
import MldsaGkr.Bridge.PhysicalProducts

namespace MldsaGkr.Bridge.InnerRelation
open Records StatementTree BatchConclusion MLDSA.Spec

/-- on one bounded word stack. reindex preserves the numeric word address. -/
structure PhysicalGood (n : Shape) (D : Digest) (g : Stack n.size) : Prop where
  /-- family starts on physical BF and Pointwise bits. -/
  bf : BFTables (reindex n.pow_depth g)
  pw : PWTable (reindex n.pow_depth g)
  /-- retained row constraints cubes and retained bit selectors. -/
  cubes : ∀ i t, ConstraintWiring.CubeRows (reindex n.pow_depth g) i t
  pins : ∀ i f, ConstraintWiring.Equations (reindex n.pow_depth g) i f
  /-- active K words with multiplicity across all padded positions. -/
  matrix : PhysicalProducts.words (reindex n.pow_depth g) .xa =
    PhysicalProducts.words (reindex n.pow_depth g) .ah
  ball : PhysicalProducts.words (reindex n.pow_depth g) .sc =
    PhysicalProducts.words (reindex n.pow_depth g) .sj
  hint : PhysicalProducts.words (reindex n.pow_depth g) .hd =
    PhysicalProducts.words (reindex n.pow_depth g) .rd
  /-- two physical halves, PermutationHead heads and DigestLane public digest lanes. -/
  keccak : PhysicalKeccak.Equations n g D

abbrev Good (n : Count) := PhysicalGood (n : Shape)

end MldsaGkr.Bridge.InnerRelation
