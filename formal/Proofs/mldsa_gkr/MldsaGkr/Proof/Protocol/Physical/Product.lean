import MldsaGkr.Proof.Protocol.Physical.Shift
import MldsaGkr.Verifier.Sets.Premises

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Bridge.Sets (Stack position Products)
open MldsaGkr.Reduction
open Reduction.ProductDescent (Tree)
open Reduction.ProductTreeStep
open Reduction.ProductTreeStep.Physical (node node_succ node_zero)
open Reduction.Sets
open MldsaGkr.Verifier (pinE_embed PointClaim productLevels)
open Verifier.Sets
open Profiles (layout)
open MldsaGkr.Verifier (rawError)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open VerifierProgram
open scoped ENNReal Classical
noncomputable section

-- A true root admits the constant-zero route. The protocol proof below uses
-- the actual random route to propagate any incorrect root to a leaf.
theorem honest_descent {a : Table E} {height : Nat} {root : E}
    (h : root = node height a 0) : Descent a height root := by
  let pt := fun k : Nat => List.ofFn (fun _ : Fin k => (0 : E))
  refine ⟨pt,fun j => mle (pt j) (node (height-j) a), rfl, ?_, ?_, ?_⟩
  · simpa only [show pt 0 = [] from rfl,Nat.sub_zero,mle_nil] using h.symm
  · simp only [Nat.sub_self,node_zero]
  intro j hj
  let t := node (height-(j+1)) a
  refine ⟨fun _ => 0,0,mle (pt j) (lo t),mle (pt j) (hi t),?_,?_,fun _ => ⟨rfl,rfl⟩,?_⟩
  · exact List.ofFn_succ
  · dsimp only [pt]
    rw [List.ofFn_succ,prepend_pair]
  · intro _ _
    dsimp only
    rw [show height-j = height-(j+1)+1 by omega,node_succ,descent_sum]

variable (p : Params) (hp : Wide p) {d : Nat} (g : Stack (2^d))

def Ready : Prop := (∀ i, Cubes p (position g i)) ∧ ∀ i, LinearBits p (position g i)

def leafTable (β : E) (t : Tree) : Table E := committed pinE_embed p g β t
def treeDepth (d : Nat) (t : Tree) := rowLog p t + d

def rowLead (d : Nat) := rawError ((layout (variant p hp)).rowLog+d+
    ((layout (variant p hp)).equations+6-1))

theorem rowLead_le (hd : d ≤ 23) : rawError 1 + rowLead p hp d ≤ εmsg := by
  rw [rowLead,raw_add]
  apply raw_le
  rcases hp with rfl|rfl
  · change 1+(14+d+470) ≤ 2^64
    omega
  · change 1+(15+d+518) ≤ 2^64
    omega

private def rootWrong (β : E) (item : Tree × E) :=
  item.2 ≠ mle [] (node (treeDepth p d item.1) (leafTable p g β item.1))

def leafWrong (β : E) (item : Tree × PointClaim) :=
  item.2.2 ≠ mle item.2.1 (leafTable p g β item.1)

private def walkSpec (T : ℝ≥0∞) (hT : rawError 1 + T ≤ εmsg) (β : E) (ts : List (Tree × E)) (carry : Prop) :
    Spec (ts.mapM fun (t,v) => productLevels (treeDepth p d t) ([],v))
      (fun _ => carry ∨ ∃ i ∈ ts, rootWrong p g β i)
      (fun cs _ => carry ∨ ∃ i ∈ (ts.map Prod.fst).zip cs, leafWrong p g β i) εmsg (nextLead ts.length T) T := by
  induction ts generalizing carry with
  | nil =>
    exact (Spec.ret []).mono (fun _ h => by simpa using h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | cons i ts ih =>
    rcases i with ⟨t,v⟩
    rw [List.mapM_cons]
    let rest := ∃ i ∈ ts, rootWrong p g β i
    have dim : nextLead (treeDepth p d t) (nextLead ts.length T) = 0 := by
      have pos : 0 < rowLog p t := by cases t <;> simp [rowLog,Rows.Parametric.matrixLog] <;> split <;> decide
      simp [nextLead,treeDepth,Nat.ne_of_gt pos]
    refine ((productLevelsSpec (nextLead ts.length T)
      ((add_le_add le_rfl (nextLead_le ts.length T)).trans hT) (carry ∨ rest) (leafTable p g β t) (treeDepth p d t) [] v).mono
      (fun _ h => ?_) (fun _ _ h => h) le_rfl dim.le le_rfl).bind' ?_
    · rcases h with h | ⟨i,hi,h⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨i,hi,h⟩)
    · intro c
      refine ((ih (carry ∨ leafWrong p g β (t,c))).mono (fun _ h => ?_)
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

private def rootValues (a b c d e f : E) : Tree → E
  | .xa => a | .sc => b | .hd => c | .ah => d | .sj => e | .rd => f

private def checkedRoots (hd : d ≤ 23) (β : E) (carry : Prop) (ready : ¬carry → Ready p g) (roots : List E) :
    Spec (do require (prodE (roots.take 3) = prodE (roots.drop 3))
             let leaves ← ((Data.productRhos (variant p hp)).zip roots).mapM fun (rho,v) => productLevels (rho+d) ([],v)
             return (β,leaves))
      (fun _ => roots.length = 6 ∧ (carry ∨ (¬ Products p g ∧ ShiftOK pinE_embed p g β)))
      (fun (z,cs) _ => carry ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong p g z i) εmsg 0 (rowLead p hp d) := by
  by_cases hs : roots.length = 6
  · rcases roots with _ | ⟨a,roots⟩
    · simp at hs
    rcases roots with _ | ⟨b,roots⟩
    · simp at hs
    rcases roots with _ | ⟨c,roots⟩
    · simp at hs
    rcases roots with _ | ⟨d₁,roots⟩
    · simp at hs
    rcases roots with _ | ⟨e,roots⟩
    · simp at hs
    rcases roots with _ | ⟨f,roots⟩
    · simp at hs
    have hn : roots = [] := List.length_eq_zero_iff.mp (by simpa using hs)
    subst roots
    let roots := rootValues a b c d₁ e f
    let ts := ProductDescent.tables.map fun t => (t,roots t)
    have order : Data.productRhos (variant p hp) = ProductDescent.tables.map (rowLog p) := by
      rcases hp with rfl | rfl <;> rfl
    rw [order]
    apply (Spec.require (Post := fun _ _ => carry ∨ ∃ i ∈ ts, rootWrong p g β i) _).bind'
    · intro _
      apply (walkSpec p g (rowLead p hp d) (rowLead_le p hp hd) β ts carry).bind'
      intro cs
      exact (Spec.ret (β,cs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
    · intro _ h pass
      rcases h.2 with hc | hw
      · exact Or.inl hc
      · by_cases hc : carry
        · exact Or.inl hc
        right
        by_contra none
        apply hw.1
        apply products pinE_embed p g β hp hd hw.2 (ready hc).1 (ready hc).2 roots
        · intro t
          apply honest_descent
          have mem : t ∈ ProductDescent.tables := by cases t <;> decide
          have correct : ¬rootWrong p g β (t,roots t) :=
            fun bad => none ⟨_, List.mem_map.mpr ⟨t,mem,rfl⟩,bad⟩
          unfold rootWrong at correct
          simp only [treeDepth,mle_nil,not_not] at correct
          rw [Nat.add_comm d]
          exact correct
        · simpa [roots,rootValues,prodE] using pass
  · exact Spec.dead.mono (fun _ h => hs h.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

def fixedProductSpecAll (hd : d ≤ 23) (carry : Prop) (ready : ¬carry → Ready p g) :
    Spec (productFrag (variant p hp) d) (fun _ => carry ∨ ¬ Products p g)
      (fun (z,cs) _ => carry ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong p g z i)
      εmsg (rawError ((layout (variant p hp)).degree*2^d)) (rowLead p hp d) := by
  delta productFrag
  simp only [grindingBits,grindProofOfWork,ite_true,VerifierProgram.ret_bind,VerifierProgram.bind_eq]
  apply (betaSpecAll p hp g carry).bind'
  intro β
  apply (LeanVM.Protocol.EndToEnd.Front.readNSuccSpec
    (fun _ => carry ∨ (¬Products p g ∧ ShiftOK pinE_embed p g β)) (fun _ _ h => h) (T := 0) zero_le 5).bind'
  exact checkedRoots p hp g hd β carry ready

abbrev selectedStack (n : Subject (variant p hp)) := stack n.toHeaderShape.toShape

def productSpec (n : Subject (variant p hp)) (hd : n.depth ≤ 23)
    (dig : Verifier.Digest) (h₀ : List Ev) (pending : Candidate n.toHeaderShape.toShape → Prop)
    (ready : ∀ q, ¬pending q → Ready p (selectedStack p hp n q)) :
    Spec (productFrag (variant p hp) n.depth)
      (fun _ => n.separated h₀ ∧ (n.good dig h₀ ∨ ∀ q, n.winner h₀ = some q →
        pending q ∨ ¬ Products p (selectedStack p hp n q)))
      (fun (β,cs) _ => n.separated h₀ ∧ (n.good dig h₀ ∨ ∀ q, n.winner h₀ = some q →
        pending q ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong p (selectedStack p hp n q) β i))
      εmsg (rawError ((layout (variant p hp)).degree*2^n.depth)) (rowLead p hp n.depth) := by
  cases sel : n.winner h₀ with
  | none =>
    apply ((fixedProductSpecAll p hp (fun _ => 0) hd True (by simp)).frame (fun _ => n.separated h₀)
      (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
    · exact fun _ h => ⟨h.1, Or.inl trivial⟩
    · exact fun _ _ h => ⟨h.1, Or.inr (fun _ e => by contradiction)⟩
  | some q =>
    apply ((fixedProductSpecAll p hp (selectedStack p hp n q) hd (n.good dig h₀ ∨ pending q)
      (fun h => ready q (fun e => h (.inr e)))).frame
      (fun _ => n.separated h₀) (fun _ _ h => h)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨hs,hg|hd⟩
      · exact ⟨hs, Or.inl (Or.inl hg)⟩
      · exact ⟨hs,(hd q rfl).imp_left Or.inr⟩
    · rintro ⟨β,cs⟩ _ ⟨hs,(hg|hpend)|hw⟩
      · exact ⟨hs, Or.inl hg⟩
      · exact ⟨hs, Or.inr (fun q' he => by cases he; exact Or.inl hpend)⟩
      · exact ⟨hs, Or.inr (fun q' he => by cases he; exact Or.inr hw)⟩

end
end MldsaGkr.Proof.Protocol.Physical
