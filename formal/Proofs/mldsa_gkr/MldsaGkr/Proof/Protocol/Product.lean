import MldsaGkr.Proof.Protocol.Joint
import MldsaGkr.Reduction.ProductDescent
import MldsaGkr.Proof.Protocol.Sampling
import MldsaGkr.Proof.Keccak.Spec

namespace MldsaGkr.Proof.Protocol

open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction ProductTreeStep
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open VerifierProgram
open scoped ENNReal
noncomputable section
open scoped Classical

/-- A carried failure, including GoodCand, can make the shift harmless. -/
def betaSpecAll {p : Nat} (g : Stack (2^p)) (carry : Prop) :
    Spec sampleChallenge (fun _ => carry ∨ ¬ ProductShift.TaggedEqual g)
      (fun β _ => carry ∨ β ∉ ProductShift.badShifts pinE_embed g)
      εmsg (rawError (5720 * 2^p)) 0 := by
  apply sampleCount
  rintro (hc | hw)
  · simp [hc]
  · exact (Finset.card_le_card (fun _ hx => by
      simp only [Finset.mem_filter] at hx
      exact Classical.byContradiction fun hn => hx.2 (Or.inr hn))).trans
      (ProductShift.bad_shifts_le_all pinE_embed g hw)

private theorem quad_message (claim r a b x : E) :
    polyEval [claim + r * (a+b), a, b] x = (received claim r a b).eval x := by
  simp [polyEval, received, quad]
  ring

def productRoundSpec (carry : Prop) (rs : List E) (a b : Table E) (claim r c₁ c₂ : E) :
    Spec sampleChallenge (fun _ => carry ∨ claim ≠ partialSum (r :: rs) a b)
      (fun x _ => carry ∨ polyEval [claim + r*(c₁+c₂), c₁, c₂] x ≠
        partialSum rs (fold x a) (fold x b)) εmsg (rawError 3) 0 := by
  apply sampleCount
  rintro (hc | hw)
  · simp [hc]
  · apply (Finset.card_le_card _).trans (normalized_round_escape rs a b claim r c₁ c₂ hw)
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← quad_message, honest_eval]
    simp only [Finset.mem_filter] at hx
    exact Classical.byContradiction fun hn => hx.2 (Or.inr hn)

def productChildSpec (T : ℝ≥0∞) (carry : Prop) (rs : List E) (child : Table E) (l u : E) :
    Spec sampleChallenge
      (fun _ => carry ∨ l ≠ mle rs (lo child) ∨ u ≠ mle rs (hi child))
      (fun y _ => carry ∨ l + y*(l+u) ≠ mle (y::rs) child) εmsg (rawError 1 + T) T := by
  apply sampleCountTail
  rintro (hc | hw)
  · simp [hc]
  · apply (Finset.card_le_card _).trans (child_draw_escape l u _ _ hw)
    intro y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [line_eval, line_eval, ← mle_cons, blend_wire]
    simp only [Finset.mem_filter] at hy
    exact Classical.byContradiction fun hn => hy.2 (Or.inr hn)

private theorem small_price {k : Nat} (hk : k ≤ 8) : rawError k ≤ εmsg := by
  simpa [rawError] using LeanVM.Protocol.EndToEnd.Sound.discount_le 0 k (hk.trans (by decide))

private def cofactorSpec (carry : Prop) (rs : List E) (a b : Table E) (claim : E) :
    Spec (sumcheck claim 3 (rs.map some)) (fun _ => carry ∨ claim ≠ partialSum rs a b)
      (fun (x,v) _ => carry ∨ v ≠ mle x a * mle x b) εmsg 0 0 := by
  induction rs generalizing claim a b with
  | nil =>
    apply (Spec.ret ([],claim)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    intro _ h
    simpa [ProductTreeStep.partialSum] using h
  | cons r rs ih =>
    let pre := carry ∨ claim ≠ partialSum (r::rs) a b
    let body (u v : E) := do
      let c ← sampleChallenge
      let (x, y) ← sumcheck (polyEval [claim + r*(u+v),u,v] c) 3 (rs.map some)
      return (c::x, y)
    have rep : sumcheck claim 3 ((r::rs).map some) =
        (do let u ← readScalar; let v ← readScalar; body u v) := by
      simp [body, sumcheck, sumcheckRoundPoly, readScalars,  sumE, VerifierProgram.bind_assoc,
        VerifierProgram.pure_eq, VerifierProgram.ret_bind]
    rw [rep]
    apply (Spec.readE (Post := fun _ _ => pre) (fun _ _ h => h) (T := 0) zero_le).bind'
    intro u
    apply (Spec.readE (Post := fun _ _ => pre) (fun _ _ h => h) (small_price (k := 3) (by decide))).bind'
    intro v
    apply (productRoundSpec carry rs a b claim r u v).bind'
    intro c
    apply (ih (fold c a) (fold c b) _).bind'
    rintro ⟨x,y⟩
    apply (Spec.ret (c::x,y)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
    intro _ h
    simpa only [mle_fold] using h

/-- A full PRODUCT tree ends with its physical leaf evaluation still false,
    unless another pending claim was carried through the tree. -/
def nextLead (n : Nat) (T : ℝ≥0∞) : ℝ≥0∞ := if n = 0 then T else 0

theorem nextLead_le (n : Nat) (T : ℝ≥0∞) : nextLead n T ≤ T := by
  unfold nextLead; split <;> simp

def productLevelsSpec (T : ℝ≥0∞) (hT : rawError 1 + T ≤ εmsg) (carry : Prop) (table : Table E) :
    (n : Nat) → (pt : List E) → (v : E) →
    Spec (productLevels n (pt,v)) (fun _ => carry ∨ v ≠ mle pt (Physical.node n table))
      (fun (x,c) _ => carry ∨ c ≠ mle x table) εmsg (nextLead n T) T
  | 0, pt, v => (Spec.ret (pt,v)).mono (fun _ h => by simpa using h)
      (fun _ _ h => h) le_rfl le_rfl le_rfl
  | n+1, pt, v => by
    let child := Physical.node n table
    unfold productLevels
    apply ((cofactorSpec carry pt (lo child) (hi child) v).mono
      (fun _ h => by rw [Physical.node_succ] at h; exact h)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
    rintro ⟨x,c⟩
    let wrong := carry ∨ c ≠ mle x (lo child)*mle x (hi child)
    apply (Spec.readE (Post := fun _ _ => wrong) (fun _ _ h => h) (T := 0) zero_le).bind'
    intro l
    have cap : rawError 1 + nextLead n T ≤ εmsg := (add_le_add le_rfl (nextLead_le n T)).trans hT
    apply (Spec.readE (Post := fun _ _ => wrong) (fun _ _ h => h) cap).bind'
    intro u
    apply (Spec.require (Post := fun _ _ => carry ∨ l ≠ mle x (lo child) ∨ u ≠ mle x (hi child))
      (fun _ h pass => h.imp_right (fun hw => incorrect_child hw pass.symm))).bind'
    intro _
    apply (productChildSpec (nextLead n T) carry x child l u).bind'
    intro y
    exact productLevelsSpec T hT carry table n (y::x) (l+y*(l+u))


private abbrev TreeId := MldsaGkr.Bridge.PhysicalProducts.Table

def leafTable {p : Nat} (g : Stack (2^p)) (β : E) (t : TreeId) : Table E :=
  fun i => (Physical.leaves pinE_embed g β t)[i]?.getD 1

private def treeDepth (p : Nat) (t : TreeId) := Physical.rowLog t + p

private def rootWrong {p : Nat} (g : Stack (2^p)) (β : E) (item : TreeId × E) :=
  item.2 ≠ mle [] (Physical.node (treeDepth p item.1) (leafTable g β item.1))

def leafWrong {p : Nat} (g : Stack (2^p)) (β : E) (item : TreeId × PointClaim) :=
  item.2.2 ≠ mle item.2.1 (leafTable g β item.1)

private def walkSpec {p : Nat} (T : ℝ≥0∞) (hT : rawError 1 + T ≤ εmsg) (g : Stack (2^p)) (β : E) (ts : List (TreeId × E)) (carry : Prop) :
    Spec (ts.mapM fun (t,v) => productLevels (treeDepth p t) ([],v))
      (fun _ => carry ∨ ∃ i ∈ ts, rootWrong g β i)
      (fun cs _ => carry ∨ ∃ i ∈ (ts.map Prod.fst).zip cs, leafWrong g β i) εmsg (nextLead ts.length T) T := by
  induction ts generalizing carry with
  | nil =>
    exact (Spec.ret []).mono (fun _ h => by simpa using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | cons i ts ih =>
    rcases i with ⟨t,v⟩
    rw [List.mapM_cons]
    let rest := ∃ i ∈ ts, rootWrong g β i
    have dim : nextLead (treeDepth p t) (nextLead ts.length T) = 0 := by
      have pos : 0 < Physical.rowLog t := by cases t <;> decide
      simp [nextLead,treeDepth,Nat.ne_of_gt pos]
    refine ((productLevelsSpec (nextLead ts.length T)
      ((add_le_add le_rfl (nextLead_le ts.length T)).trans hT) (carry ∨ rest) (leafTable g β t) (treeDepth p t) [] v).mono
      (fun _ h => ?_) (fun _ _ h => h) le_rfl dim.le le_rfl).bind' ?_
    · rcases h with h | ⟨i,hi,h⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨i,hi,h⟩)
    · intro c
      refine ((ih (carry ∨ leafWrong g β (t,c))).mono (fun _ h => ?_)
        (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' ?_
      · rcases h with (hc | hr) | hw
        · exact Or.inl (Or.inl hc)
        · exact Or.inr hr
        · exact Or.inl (Or.inr hw)
      · intro cs
        apply (Spec.ret (c::cs)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
        intro _ h
        rcases h with (hc | hw) | ⟨i,hi,hw⟩
        · exact Or.inl hc
        · exact Or.inr ⟨(t,c), List.mem_cons_self, hw⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hw⟩

private def rootValues (a b c d e f : E) : TreeId → E
  | .xa => a | .sc => b | .hd => c | .ah => d | .sj => e | .rd => f

private def checkedRoots {p : Nat} (hp : p ≤ 53) (g : Stack (2^p)) (β : E) (carry : Prop) (roots : List E) :
    Spec (do require (prodE (roots.take 3) = prodE (roots.drop 3))
             let leaves ← (Data.productRhos.zip roots).mapM fun (rho,v) => productLevels (rho+p) ([],v)
             return (β,leaves))
      (fun _ => roots.length = 6 ∧ (carry ∨ β ∉ ProductShift.badShifts pinE_embed g))
      (fun (z,cs) _ => carry ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong g z i) εmsg 0 (rowLead p) := by
  by_cases hs : roots.length = 6
  · rcases roots with _ | ⟨a,roots⟩
    · simp at hs
    rcases roots with _ | ⟨b,roots⟩
    · simp at hs
    rcases roots with _ | ⟨c,roots⟩
    · simp at hs
    rcases roots with _ | ⟨d,roots⟩
    · simp at hs
    rcases roots with _ | ⟨e,roots⟩
    · simp at hs
    rcases roots with _ | ⟨f,roots⟩
    · simp at hs
    have hn : roots = [] := List.length_eq_zero_iff.mp (by simpa using hs)
    subst roots
    let roots := rootValues a b c d e f
    let ts := ProductDescent.tables.map fun t => (t,roots t)
    apply (Spec.require (Post := fun _ _ => carry ∨ ∃ i ∈ ts, rootWrong g β i) _).bind'
    · intro _
      apply (walkSpec (rowLead p) (rowLead_le hp) g β ts carry).bind'
      intro cs
      exact (Spec.ret (β,cs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
    · intro _ h pass
      rcases h.2 with hc | hw
      · exact Or.inl hc
      · obtain ⟨t, ht⟩ := Physical.incorrect_root pinE_embed g β hw roots (by
          simpa [roots, rootValues, prodE] using pass)
        have mem : t ∈ ProductDescent.tables := by cases t <;> decide
        refine Or.inr ⟨(t,roots t), List.mem_map.mpr ⟨t,mem,rfl⟩, ?_⟩
        rw [Physical.first_parent, ← Physical.root_eq] at ht
        change roots t ≠ mle [] (Physical.node (treeDepth p t) (leafTable g β t))
        rw [mle_nil, treeDepth, Nat.add_comm]
        exact ht
  · exact Spec.dead.mono (fun _ h => hs h.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- The fixed-stack PRODUCT fragment reduces its three multiset claims to the six leaves. -/
def fixedProductSpecAll {p : Nat} (hp : p ≤ 53) (g : Stack (2^p)) (carry : Prop) :
    Spec (productFrag p) (fun _ => carry ∨ ¬ ProductShift.TaggedEqual g)
      (fun (z,cs) _ => carry ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong g z i) εmsg (rawError (5720*2^p)) (rowLead p) := by
  unfold productFrag
  simp only [grindingBits,grindProofOfWork,ite_true,VerifierProgram.ret_bind,VerifierProgram.bind_eq]
  apply (betaSpecAll g carry).bind'
  intro β
  apply (LeanVM.Protocol.EndToEnd.Front.readNSuccSpec
    (fun _ => carry ∨ β ∉ ProductShift.badShifts pinE_embed g) (fun _ _ h => h) (T := 0) zero_le 5).bind'
  exact checkedRoots hp g β carry

open MldsaGkr.Bridge.StatementTree (Count)

def selectedStack (n : Verifier.Subject) (q : Keccak.Candidate n) :=
  MldsaGkr.Bridge.BatchConclusion.reindex n.pow_depth (Keccak.stack n q)

/-- Carry the untested relations on the candidate selected by the out-of-domain answer.
    the executable verifier's stability transports this frozen prefix on whole-program histories. -/
def productSpec (n : Verifier.Subject) (hp : n.depth ≤ 53)
    (d : Verifier.Digest) (h₀ : List Ev) (pending : Keccak.Candidate n → Prop) :
    Spec (productFrag n.depth)
      (fun _ => n.separated h₀ ∧ (n.good d h₀ ∨ ∀ q, n.winner h₀ = some q →
        pending q ∨ ¬ ProductShift.TaggedEqual (selectedStack n q)))
      (fun (β,cs) _ => n.separated h₀ ∧ (n.good d h₀ ∨ ∀ q, n.winner h₀ = some q →
        pending q ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong (selectedStack n q) β i))
      εmsg (rawError (5720*2^n.depth)) (rowLead n.depth) := by
  cases sel : n.winner h₀ with
  | none =>
    apply ((fixedProductSpecAll hp (fun _ => 0) True).frame (fun _ => n.separated h₀)
      (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
    · exact fun _ h => ⟨h.1, Or.inl trivial⟩
    · exact fun _ _ h => ⟨h.1, Or.inr (fun _ e => by contradiction)⟩
  | some q =>
    apply ((fixedProductSpecAll hp (selectedStack n q) (n.good d h₀ ∨ pending q)).frame
      (fun _ => n.separated h₀) (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨hs,hg|hd⟩
      · exact ⟨hs, Or.inl (Or.inl hg)⟩
      · exact ⟨hs,(hd q rfl).imp_left Or.inr⟩
    · rintro ⟨β,cs⟩ _ ⟨hs,(hg|hp)|hw⟩
      · exact ⟨hs, Or.inl hg⟩
      · exact ⟨hs, Or.inr (fun q' he => by cases he; exact Or.inl hp)⟩
      · exact ⟨hs, Or.inr (fun q' he => by cases he; exact Or.inr hw)⟩

end
end MldsaGkr.Proof.Protocol
