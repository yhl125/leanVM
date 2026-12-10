import MldsaGkr.Soundness.Census

namespace MldsaGkr.Census
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option maxRecDepth 8192

theorem pay (w : Weight) {n g} (hn : 0<n) (hg : g≠0) (fee d : Nat) :
    Earns w (Fits.workOps g ++ draws n) (fee :: List.replicate n d) (w g fee) := by
  simpa [Fits.workOps,hg] using boundary_draws w (o:=.work g) rfl hn fee d

/-- Normalized PRODUCT has k, k+1, ... rounds before the successive child draws. -/
theorem product_levels (w : Weight) (n k : Nat) :
    Earns w (productOps n k) (Tariff.levels n k)
      ((n*k + n.choose 2)*w 0 3 + n*w 0 1) := by
  induction n generalizing k with
  | zero => simpa [productOps,Tariff.levels] using Earns.empty w
  | succ n ih =>
    have child : Earns w (reads 2 ++ [.draw]) [0,1,0] (w 0 1) := ⟨rfl,fun _ => rfl⟩
    have part := ((rounds w (by decide : 0<2) k 3).append child).append (ih (k+1))
    convert part using 1
    · simp only [productOps,List.append_assoc]
    · rfl
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring

def treeWeight (w : Weight) (p rho : Nat) := (rho+p).choose 2*w 0 3 + (rho+p)*w 0 1

def productAmount (w : Weight) (p : Nat) := w (grindingBits (5720*2^p)) (5720*2^p) +
    (Data.productRhos.map (treeWeight w p)).sum

theorem product_bill (w : Weight) (p : Nat) :
    Earns w (productPlan p) (Tariff.product p) (productAmount w p) := by
  have pos : 8<5720*2^p := by have := Nat.two_pow_pos p; lia
  have start := (pay w (by decide : 0<1) (positive_work pos) (5720*2^p) 0).append (read w 6 0)
  rw [productPlan, Tariff.product, productAmount, Nat.mul_comm (2^p) 5720]
  refine start.append (Earns.constraintRows (v:=treeWeight w p) ?_ _)
  intro rho
  simpa [treeWeight] using product_levels w (rho+p) 0

private theorem reads_only (w : Weight) (ns : List Nat) (f : Nat) :
    Earns w (ns.flatMap reads) (Tariff.copies (ns.flatMap reads) f) 0 := by
  induction ns with
  | nil => exact .empty _
  | cons n ns ih =>
    simpa only [List.flatMap_cons,Tariff.copies,List.length_append,List.replicate_add,reads,List.length_replicate,Nat.add_zero] using (read w n f).append ih

def rowAmount (w : Weight) (p : Nat) :=
  w (grindingBits (14+p+451+5)) (14+p+451+5) + (14+p)*w 0 4

theorem row_bill (w : Weight) (p : Nat) : Earns w (rowOps p) (Tariff.row p) (rowAmount w p) := by
  have tau := pay w (by lia : 0<14+p+1) (positive_work (by lia : 8<14+p+451+5)) (14+p+451+5) 0
  have last := (reads_only w (Data.rowTemplates.map fun t => t.columns-t.views) 0).append
    (read w 11 0)
  have build := (tau.append (rounds w (by decide : 0<4) (14+p) 4)).append last
  simpa only [rowOps,Tariff.row,rowAmount,List.flatMap_map,draws,List.replicate_add,
    List.replicate_one,List.append_assoc,Nat.add_zero,Tariff.copies,List.length_append,
    reads,List.length_replicate,List.cons_append,List.nil_append] using build

def linearAmount (w : Weight) (p : Nat) :=
  w (grindingBits (20+p+684)) (20+p+684) + (22+p)*w 0 2

theorem linear_bill (w : Weight) (p : Nat) :
    Earns w (linearOps p) (Tariff.linear p) (linearAmount w p) := by
  have tau := pay w (by lia : 0<20+p+1) (positive_work (by lia : 8<20+p+684)) (20+p+684) 0
  have build := (tau.append (rounds w (by decide : 0<2) (22+p) 2)).append (read w 64 0)
  simpa only [linearOps,Tariff.linear,linearAmount,draws,List.replicate_add,List.replicate_one,
    List.append_assoc,Nat.add_zero,List.cons_append,List.nil_append,show 20+p+685-1=20+p+684 by lia] using build

end MldsaGkr.Census
