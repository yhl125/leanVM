import MldsaGkr.Profiles.Queries
import MldsaGkr.Profiles.Ledger

namespace MldsaGkr.Profiles
open MldsaGkr.Verifier LeanVM.Protocol.Compile.VerifierProgram

theorem front_ops (x : Variant) (p : Nat) :
    (∀ g, Op.work g ∉ prefixOpsFor x p) ∧ (prefixOpsFor x p).all WhirExt.shortWidth = true := by
  constructor
  · intro g
    simp [prefixOpsFor,headOps,Exchange.ops,reads,draws]
  · have rd (n) : (reads n).all WhirExt.shortWidth = true := by
      simp [reads,WhirExt.shortWidth]
    have dr (n) : (draws n).all WhirExt.shortWidth = true := by
      simp [draws,WhirExt.shortWidth]
    simp [prefixOpsFor,headOps,Exchange.ops,List.all_flatMap,List.all_flatten,rd,dr,
      WhirExt.shortWidth]

/-- One statement for either set and any admitted depth. -/
theorem certified (x : Variant) (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 23) :
    let s := schedule x p
    CheckedFor 17 p s ∧ s.levels = (generated (p+1)).levels ∧
    StockFacts x p ∧ LevelFacts x p ∧
    (∀ pre rest lv, s.levels = pre ++ lv :: rest → LevelUse p pre rest lv) ∧
    rootFor 17 (layout x).words s = readCommitment (p+12) 64 (layout x).live ∧
    (∀ cs, CommitmentFacts x p cs) ∧ Geometry x p ∧
    FrontFacts x p ∧ ExchangeFacts x p ∧
    (∀ g, Op.work g ∉ prefixOpsFor x p) ∧ (prefixOpsFor x p).all WhirExt.shortWidth = true ∧
    (∀ w : Census.Weight, ((events x p).map (fun r => w r.work r.numerator)).sum =
      Census.classWeight w (ledger x p)) ∧
    AccountFacts x p ∧ QueryFacts x p :=
  ⟨(checked x lo hi).1, (checked x lo hi).2, stock x lo hi, levels_ok x lo hi,
    fun _ _ _ h => level_use x lo hi h, root_shape x lo hi, commitment_rows x lo hi,
    geometry x lo hi, front_checked x lo hi, exchange_facts x lo hi,
    (front_ops x p).1, (front_ops x p).2, census_eq x lo hi,
    accounts x lo hi, query_bounds x lo hi⟩

end MldsaGkr.Profiles
