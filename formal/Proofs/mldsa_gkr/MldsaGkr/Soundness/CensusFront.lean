import MldsaGkr.Soundness.Census

namespace MldsaGkr.Census
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option maxRecDepth 8192

theorem pay (w : Weight) {n g} (hn : 0<n) (hg : g≠0) (fee d : Nat) :
    Earns w (Fits.workOps g ++ draws n) (fee :: List.replicate n d) (w g fee) := by
  simpa [Fits.workOps,hg] using boundary_draws w (o:=.work g) rfl hn fee d

/-- The last PRODUCT child and the next row challenges have no intervening message. -/
theorem product_levels (w : Weight) (n k t : Nat) :
    Earns w (productOps (n+1) k) (Tariff.levels t (n+1) k)
      (((n+1)*k + (n+1).choose 2)*w 0 3 + n*w 0 1 + w 0 (1+t)) := by
  induction n generalizing k with
  | zero =>
    have child : Earns w (reads 2 ++ [.draw]) [0,1+t,0] (w 0 (1+t)) := ⟨rfl,fun _ => rfl⟩
    simpa [productOps,Tariff.levels,Tariff.nextCost,List.append_assoc] using
      (rounds w (by decide : 0<2) k 3).append child
  | succ n ih =>
    have child : Earns w (reads 2 ++ [.draw]) [0,1,0] (w 0 1) := ⟨rfl,fun _ => rfl⟩
    have part := ((rounds w (by decide : 0<2) k 3).append child).append (ih (k+1))
    convert part using 1
    · simp only [productOps,List.append_assoc]
    · rfl
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring

private theorem tree (w : Weight) (p r t : Nat) (pos : 0<r) :
    Earns w (productOps (r+p) 0) (Tariff.levels t (r+p) 0)
      ((r+p).choose 2*w 0 3 + (r+p-1)*w 0 1 + w 0 (1+t)) := by
  have eq : r+p = (r+p-1)+1 := by lia
  simpa only [Nat.mul_zero,zero_add,←eq] using product_levels w (r+p-1) 0 t

private theorem end_tree (n k : Nat) : (productOps (n+1) k).getLast? = some .draw := by
  induction n generalizing k with
  | zero => simp [productOps]
  | succ n ih => rw [productOps,List.getLast?_append,ih]; rfl

def productAmount (w : Weight) (p : Nat) :=
  ((13+p).choose 2+(9+p).choose 2+(7+p).choose 2+(12+p).choose 2+(6+p).choose 2+(10+p).choose 2)*w 0 3 +
    (56+6*p)*w 0 1 + w 0 (1+(14+p+456))

theorem product_bill (w : Weight) (p : Nat) :
    Section w (productPlan p) (Tariff.product p) (productAmount w p) := by
  have part := (read w 6 0).append (tree w p 13 0 (by decide))
    |>.append (tree w p 9 0 (by decide)) |>.append (tree w p 7 0 (by decide))
    |>.append (tree w p 12 0 (by decide)) |>.append (tree w p 6 0 (by decide))
    |>.append (tree w p 10 (14+p+456) (by decide))
  have last : (productOps (10+p) 0).getLast? = some .draw := by
    rw [show 10+p = (9+p)+1 by lia]
    exact end_tree _ _
  have h := Section.start (by decide : 0<1) (part.more (by rw [List.getLast?_append,last]; rfl))
  convert h using 1
  · simp only [productPlan,grindingBits,Fits.workOps,ite_true,List.nil_append,
      show Data.productRhos = [13,9,7,12,6,10] by decide,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,show draws 1 = [.draw] by rfl]
  · simp only [Tariff.product,Tariff.trees,show Data.productRhos = [13,9,7,12,6,10] by decide,
      Tariff.withTail,Tariff.nextCost,List.length_cons,List.length_nil,Nat.succ_ne_zero,ite_false,
      ite_true,List.append_assoc,List.append_nil,List.replicate_one]
  · unfold productAmount
    simp only [Nat.add_zero,Nat.zero_add,show 13+p-1=12+p by lia,show 9+p-1=8+p by lia,
      show 7+p-1=6+p by lia,show 12+p-1=11+p by lia,show 6+p-1=5+p by lia,show 10+p-1=9+p by lia]
    ring

private theorem reads_only (w : Weight) (ns : List Nat) (f : Nat) :
    Earns w (ns.flatMap reads) (Tariff.copies (ns.flatMap reads) f) 0 := by
  induction ns with
  | nil => exact .empty _
  | cons n ns ih =>
    simpa only [List.flatMap_cons,Tariff.copies,List.length_append,List.replicate_add,reads,List.length_replicate,Nat.add_zero] using (read w n f).append ih

def rowAmount (w : Weight) (p : Nat) := (14+p)*w 0 4 + w 0 (p+7)

theorem row_bill (w : Weight) (p : Nat) : Section w (rowOps p) (Tariff.row p) (rowAmount w p) := by
  have last := (reads_only w (Data.rowTemplates.map fun t => t.columns-t.views) 0).append
    (lastReads w (by decide : 0<11) (p+7))
  have body := (rounds w (by decide : 0<4) (14+p) 4).append last
  rw [←List.append_assoc,←List.append_assoc,←List.append_assoc,←List.append_assoc] at body
  have build := Section.start (by lia : 0<14+p+1) body
  simpa only [rowOps,Tariff.row,rowAmount,List.flatMap_map,draws,List.replicate_add,
    List.replicate_one,List.append_assoc,Nat.zero_add,Tariff.copies,List.length_append,
    reads,List.length_replicate,List.cons_append,List.nil_append,grindingBits,Fits.workOps,ite_true] using build

def linearAmount (w : Weight) (p t : Nat) := (22+p)*w 0 2 + w 0 t

theorem linear_bill (w : Weight) (p t : Nat) :
    Section w (linearOps p) (Tariff.linear p t) (linearAmount w p t) := by
  have body := (rounds w (by decide : 0<2) (22+p) 2).append (lastReads w (by decide : 0<64) t)
  rw [←List.append_assoc,←List.append_assoc] at body
  have build := Section.start (by lia : 0<20+p+1) body
  simpa only [linearOps,Tariff.linear,linearAmount,draws,List.replicate_add,List.replicate_one,
    List.append_assoc,List.cons_append,List.nil_append,grindingBits,Fits.workOps,ite_true] using build

end MldsaGkr.Census
