import InnerProver.Families.Targets
import MldsaGkr.Proof.Protocol.MatrixScalars

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction TerminalDraw GadgetLayer LinearConsistency
open MldsaGkr.Proof.Protocol

variable {p h : Nat} {g : Stack (2^(4+h))} {f : Family} {v : InputsMsg}

private theorem shape (ok : TrueInput g f v) : boundaryShape (4+h) f v := by
  obtain ⟨c,eq,_,_,vals⟩ := ok
  simp only [boundaryShape, eq, wireClaim, vals, List.length_ofFn, show 4+h-4 = h by omega]
  refine ⟨by unfold High; omega, trivial, ?_⟩
  split <;> simp

private theorem bf_row (ok : TrueInput g f v) (bf : f ≠ .pw) (s : Fin 8) :
    rowValue g (inputRowAt (4+h) f v s.val) = 0 := by
  obtain ⟨c,eq,_,_,vals⟩ := ok
  have ne : stage f ≠ .pw := by cases f <;> first | contradiction | decide
  rw [inputRowAt, eq, bf_row_truth g f bf, add_eq_zero_iff_E, vals, ite_eq_right ne,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem pw_row (ok : TrueInput g .pw v) :
    rowValue g (inputRowAt (4+h) .pw v 0) = 0 := by
  obtain ⟨c,eq,hc,_,vals⟩ := ok
  rw [inputRowAt, eq, pw_row_truth, add_eq_zero_iff_E, vals]
  exact hc

/-- The shape consumed by CompiledMatrix and the physical equations at indices 660 through 684. -/
structure Boundaries (g : Stack (2^p)) (vs : List InputsMsg) : Prop where
  shape : List.Forall₂ (boundaryShape p) families vs
  bf : ∀ (j : Fin 3) (s : Fin 8), rowValue g (inputRowAt p (bfFamily j) (vs.getD j.val noInput) s.val) = 0
  pw : rowValue g (inputRowAt p .pw (vs.getD 3 noInput) 0) = 0

theorem boundaries {vs : List InputsMsg} (ok : List.Forall₂ (TrueInput g) families vs) :
    Boundaries g vs := by
  obtain ⟨b8,_,h8,t8,rfl⟩ := List.forall₂_cons_left_iff.mp ok
  obtain ⟨b4,_,h4,t4,rfl⟩ := List.forall₂_cons_left_iff.mp t8
  obtain ⟨b1,_,h1,t1,rfl⟩ := List.forall₂_cons_left_iff.mp t4
  obtain ⟨pw,_,hp,tail,rfl⟩ := List.forall₂_cons_left_iff.mp t1
  cases tail
  refine ⟨.cons (shape h8) (.cons (shape h4) (.cons (shape h1) (.cons (shape hp) .nil))),
    ?_, pw_row hp⟩
  intro j s
  fin_cases j
  · exact bf_row h8 (by intro e; cases e) s
  · exact bf_row h4 (by intro e; cases e) s
  · exact bf_row h1 (by intro e; cases e) s

/-- NativeBF and NativePointwise enter through families_matrix. The public contribution
equals the weighted stack evaluations for arbitrary linear-check weights. -/
theorem native_public {vs : List InputsMsg} (ok : Boundaries g vs) (th : Array E)
    (y : List E) (hy : y.length = 4+h) :
    (vs.zipIdx.map fun ((c,ts),j) => rawBoundary true (fun _ => 0) (4+h) j y th c ts).sum =
      (∑ j : Fin 3, ∑ s : Fin 8, th.getD (660+8*j.val+s.val) 0 *
        lhs g (inputRowAt (4+h) (bfFamily j) (vs.getD j.val noInput) s.val)) +
      th.getD 684 0 * lhs g (inputRowAt (4+h) .pw (vs.getD 3 noInput) 0) := by
  let z := List.replicate 6 (0:E)
  let wd := List.replicate 16 (0:E)
  let x := fun i : Fin (roundCount (4+h)) => (z ++ (y ++ wd)).getD i.val 0
  have split : List.ofFn x = z ++ (y ++ wd) := ofFn_getD (by simp [z,wd,hy,roundCount,wordDim]; omega)
  have live (r : SparseRow E (4+h)) (hr : rowValue g r = 0) : evalSide true x r = lhs g r :=
    add_eq_zero_iff_E.mp hr
  have mat := families_matrix x z y wd split (by simp [z]) hy (by simp [wd]) true vs ok.shape th
  simp only [live _ ok.pw, live _ (ok.bf _ _)] at mat
  exact mat

end MldsaGkr.Prover.Families
