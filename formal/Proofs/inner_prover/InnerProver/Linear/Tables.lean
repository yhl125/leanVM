import InnerProver.Linear.Sparse
import InnerProver.Linear.Coordinates

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakGkr Finset
open MldsaGkr.Verifier (RowOpening KeccakResult)
open Bridge.Records Reduction LinearConsistency Proof.Protocol

variable {p : Nat} {os : List RowOpening}

private theorem get_bump {n : Nat} (a : Vector E n) (i j : Nat) (w : E) (hi : i < n) :
    (bump a j w).toArray.getD i 0 = a.toArray.getD i 0 + (if j = i then w else 0) := by
  have hj : i < a.toArray.size := by simpa using hi
  simp only [bump,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hj,
    Array.getElem?_eq_getElem (by simpa using hj : i < (a.toArray.modify j (· + w)).size),
    Option.getD_some,Array.getElem_modify]
  split <;> simp

private theorem cross_tracks (g : Stack (2^p)) (b k : Fin 64) :
    Tracks (cross g) (fun a => a.toArray.getD (64*b.val + k.val) 0)
      (project (fun c j => if c = b then stackBit g k j else 0)) := by
  refine ⟨?_,project_lit _⟩
  intro i a w
  rw [project_cell,cross]
  split
  · next h =>
      let j := index i a h
      let v := if a%64 = b.val then w * stackBit g k j else 0
      have eq : w * (if (⟨a%64,by omega⟩ : Fin 64) = b then stackBit g k j else 0) =
          ∑ l : Fin 64, if k = l then v else 0 := by
        rw [sum_ite_eq, ite_eq_left (mem_univ _)]
        simp [v,Fin.ext_iff,mul_ite]
      rw [eq]
      apply adds_each
      intro l s
      dsimp only
      have idx : 64*(a%64)+l.val = 64*b.val+k.val ↔ a%64 = b.val ∧ k = l := by
        rw [Fin.ext_iff]
        omega
      by_cases kl : k = l
      · subst l
        simp only [v,stackBit,bitE,j,ite_true]
        split <;> simp [get_bump _ _ _ _ (by omega : 64*b.val+k.val < 64*64), *]
      · split <;> simp [get_bump _ _ _ _ (by omega : 64*b.val+k.val < 64*64),idx,kl]
  · rw [mul_zero]
    exact adds_id

private theorem bind_tracks (z : List E) (hz : z.length = 6) (j : Index p) :
    Tracks (bindBit (p := p) (eqTable z)) (fun a => a.toArray.getD j 0)
      (project (fun b i => if i = j then eqAt z b else 0)) := by
  refine ⟨?_,project_lit _⟩
  intro i a w s
  dsimp only [bindBit]
  rw [project_cell]
  split
  · rw [get_bump _ _ _ _ j.isLt,eq_read z (a%64) (by rw [hz]; exact Nat.mod_lt _ (by decide))]
    simp only [Fin.ext_iff,ite_mul,zero_mul,mul_comm w]
  · simp

theorem cross_eq (g : Stack (2^p)) (n : Nat) (d : Verifier.Digest) (ho : openingShape p os)
    (k : KeccakResult) (vs : List InputsMsg) (τ y : List E) (ht : τ.length = 20)
    (hy : y.length = p) (t : E) (b l : Fin 64) :
    let a := emit (cross g) n os k vs τ y t (Vector.replicate _ 0)
    a.toArray.getD (64*b.val+l.val) 0 =
      ∑ j, stackBit g l j * entry (matrix n p d os k vs τ y t) b j := by
  have eq := emit_add (cross_tracks g b l) n d ho k vs τ y ht hy t (Vector.replicate _ 0)
  rw [project_eq] at eq
  have lt : 64*b.val+l.val < 4096 := by omega
  simpa [ite_mul,Array.getD_eq_getD_getElem?,lt] using eq

theorem bind_eq (n : Nat) (d : Verifier.Digest) (ho : openingShape p os)
    (k : KeccakResult) (vs : List InputsMsg) (τ y : List E) (ht : τ.length = 20)
    (hy : y.length = p) (t : E) (z : List E) (hz : z.length = 6) (j : Index p) :
    let a := emit (bindBit (p := p) (eqTable z)) n os k vs τ y t (Vector.replicate _ 0)
    a.toArray.getD j 0 =
      ∑ b : Fin 64, eqAt z b * entry (matrix n p d os k vs τ y t) b j := by
  have eq := emit_add (bind_tracks z hz j) n d ho k vs τ y ht hy t (Vector.replicate _ 0)
  rw [project_eq] at eq
  simpa [ite_mul,Array.getD_eq_getD_getElem?] using eq

end MldsaGkr.Prover.Linear
