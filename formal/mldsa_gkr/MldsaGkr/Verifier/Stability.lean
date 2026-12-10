import MldsaGkr.Verifier.Commitments
namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open MldsaGkr.Bridge.StatementTree (Count)

private theorem freshImpossible (μ : Nat) (a b : List Op) :
    noFresh μ (a ++ (oodDrawOps μ ++ b)) = false := by
  induction a with
  | nil => simp [noFresh,oodDrawOps,draws,List.prefix_append]
  | cons o os ih => simp only [List.cons_append,noFresh,ih,Bool.and_false]

private theorem oodIndex (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 12) (a b : List Op)
    (he : a ++ (oodDrawOps (16+p) ++ b) = programOps p) : a.length = 5 := by
  have hc := checkedShape_all lo hi
  simp only [checkedShape,Bool.and_eq_true] at hc
  have hno := hc.2
  by_cases h : 6 ≤ a.length
  · rw [←he,List.drop_append_of_le_length h,freshImpossible] at hno
    contradiction
  have atOp : (programOps p)[a.length]? = some (.work 15) := by
    rw [←he,List.getElem?_append_right (by lia)]
    simp [oodDrawOps]
  by_contra! hn
  have hu : a.length = 0 ∨ a.length = 1 ∨ a.length = 2 ∨ a.length = 3 ∨ a.length = 4 := by lia
  rcases hu with u|u|u|u|u <;> rw [u] at atOp <;>
    simp [programOps,reads,rootOp,List.replicate_succ] at atOp

theorem startOnRun {h : List Ev} {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 12)
    (hp : h.map EvOp <+: programOps p) : pointStart (16+p) h = 6 := by
  obtain ⟨b,hb⟩ := hp
  unfold pointStart
  dsimp only
  split
  next hs =>
    obtain ⟨a,ha⟩ := List.isSuffixOf_iff_suffix.mp hs
    have he : a ++ (oodDrawOps (16+p) ++ (.read::b)) = programOps p := by
      rw [← hb,← ha]; simp [List.append_assoc]
    have len := oodIndex p lo hi a _ he
    have hlen := congrArg List.length ha
    simp [oodDrawOps] at hlen
    lia
  next =>
    split
    next hs =>
      obtain ⟨a,ha⟩ := List.isSuffixOf_iff_suffix.mp hs
      have he : a ++ (oodDrawOps (16+p) ++ b) = programOps p := by
        rw [←hb,←ha,List.append_assoc]
      have len := oodIndex p lo hi a _ he
      have hlen := congrArg List.length ha
      simp [oodDrawOps] at hlen
      lia
    next => rfl

end MldsaGkr.Verifier
