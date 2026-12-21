import MldsaGkr.Contraction.Sets.Basis

namespace MldsaGkr.Contraction.Sets

def rhos : Lane → List Nat
  | .ml44 => Verifier.Data.productRhos
  | .wide v => Verifier.Sets.Data.productRhos v

theorem tree_logs (l : Lane) :
    rhos l = match l with
      | .ml44 => [13,9,7,12,6,10]
      | .wide .dsa65 => [14,9,7,13,6,11]
      | .wide .dsa87 => [15,9,7,14,6,11] := by
  rcases l with _|(_|_) <;> rfl

/-- Four header cells, two root cells, the out-of-domain answer and six product roots. -/
def forest (l : Lane) (tree : Cursor → Nat → Tree) (p : Nat) :=
  (rhos l).foldl (fun (c,ts) ρ =>
    let t := tree c (p+ρ)
    (t.next, ts ++ [t])) ((⟨13,p+l.base+1⟩ : Cursor), ([] : List Tree))

theorem six_trees (l : Lane) (p : Nat) : forest l stored p = forest l indexed p := by
  rw [show stored = indexed from funext fun c => funext (triangular_induction c)]

end MldsaGkr.Contraction.Sets
