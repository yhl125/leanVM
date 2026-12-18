import MldsaGkr.Soundness.CensusFront

namespace MldsaGkr.Census
open LeanVM (log2Ceil)

variable {α : Type}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option maxRecDepth 8192

def layerAmount (w : Weight) (width gates t : Nat) :=
  w 0 92 + width*w 0 3 + gates*w 0 3 + w 0 (2+t)

private theorem layer_bill (w : Weight) (width gates t : Nat) :
    Earns w (fixedOps width gates)
      (Tariff.fixedLayer width (log2Ceil gates) t) (layerAmount w width (log2Ceil gates) t) := by
  have head := lastReads w (by decide : 0<productBits) 92
  have tail : Earns w (reads 3 ++ [.draw]) [2,2,2+t,0] (w 0 (2+t)) := ⟨rfl,fun _ => rfl⟩
  unfold fixedOps
  rw [List.append_assoc _ (reads 3)]
  simpa only [grindingBits,Fits.workOps,ite_true,List.append_nil,Tariff.fixedLayer,layerAmount] using
    head.append (rounds w (by decide : 0<2) width 3)
      |>.append (rounds w (by decide : 0<3) (log2Ceil gates) 3) |>.append tail

def keccakLayerAmount (w : Weight) (width : Nat) :=
  w 0 92 + width*w 0 3 + keccakLocalBits*w 0 3 + w 0 4

private theorem keccak_layer (w : Weight) (width : Nat) (extra : Nat) :
    Earns w (keccakLayerOps width ++ draws extra)
      (Tariff.keccakLayer width ++ List.replicate extra 0) (keccakLayerAmount w width) := by
  have head := lastReads w (by decide : 0<productBits) 92
  have tail := reads_draws w (by decide : 0<3) (by lia : 0<extra+1) 4 0
  simpa only [keccakLayerOps,Tariff.keccakLayer,keccakLayerAmount,draws,List.replicate_succ,
    List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append] using
    head.append (rounds w (by decide : 0<2) width 3)
      |>.append (rounds w (by decide : 0<3) keccakLocalBits 3) |>.append tail

def keccakAmount (w : Weight) (p : Nat) :=
  w 0 6 +
  keccakDepth * keccakLayerAmount w (p+7-4+keccakSegmentBits) +
  (p+7+qkeccakSlotBits)*w 0 2 + w 0 (p+20)

theorem keccak_bill (w : Weight) {p : Nat} (_lo : 4≤p) :
    Section w (keccakOps p) (Tariff.keccak p) (keccakAmount w p) := by
  have coord := reads_draws w (by decide : 0<25) (by decide : 0<5+keccakSegmentBits) 6 0
  let k := p+7-4+keccakSegmentBits
  have single : Earns w (keccakLayerOps k) (Tariff.keccakLayer k) (keccakLayerAmount w k) := by
    simpa [draws] using keccak_layer w k 0
  have layers : Earns w ((List.replicate keccakDepth (keccakLayerOps k)).flatten ++ [.draw])
      ((List.replicate keccakDepth (Tariff.keccakLayer k)).flatten ++ [0])
      (keccakDepth * keccakLayerAmount w k) := by
    rw [show keccakDepth = 11+1 by decide,List.replicate_succ' (n:=11),List.replicate_succ' (n:=11),
      List.flatten_append,List.flatten_append,List.flatten_singleton,List.flatten_singleton,
      List.append_assoc,List.append_assoc,Nat.succ_mul]
    exact (single.iterate 11).append (keccak_layer w k 1)
  have chain := coord.append (read w 1 2) |>.append layers
    |>.append (rounds w (by decide : 0<2) (p+7+qkeccakSlotBits) 2)
    |>.append (lastReads w (by decide : 0<kBits) (p+20))
  rw [←List.append_assoc _ (reads kBits) [.draw], ←List.append_assoc _ (List.replicate kBits _) [0]] at chain
  have all := Section.start (by lia : 0<p+7) chain
  simpa only [Tariff.keccak,keccakOps,keccakAmount,draws,List.replicate_add,
    List.replicate_one,List.append_assoc,List.cons_append,List.nil_append,Nat.add_zero,k,
    grindingBits,Fits.workOps,ite_true] using all

/-- In descending layer order, the original layer index counts the remaining layers. -/
private theorem tail_index (t : Nat) (f : Nat → α × Nat → List Nat) (xs : List α) :
    Tariff.withTail t f xs.zipIdx.reverse =
      xs.zipIdx.reverse.flatMap (fun x => f (Tariff.nextCost x.2 t) x) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp [List.zipIdx_append,Tariff.withTail,ih]

def layerWeight (w : Weight) (k : Nat) (f : Family) (t : Nat) (x : Nat × Nat) :=
  if f != .pw && x.2 == 3 then 10*w 0 3
  else layerAmount w (k-4) (log2Ceil x.1) (Tariff.nextCost x.2 (Tariff.atTargets f t))

def gadgetAmount (w : Weight) (k : Nat) (f : Family) (t : Nat) (widths : List Nat) :=
  (widths.zipIdx.map (layerWeight w k f t)).sum + if f = .pw then 0 else w 0 t

theorem gadget_bill (w : Weight) (p : Nat) (f : Family) (ls : List (List α)) (extra t : Nat) (ne : ls ≠ []) :
    Section w (gadgetOps p f ls extra) (Tariff.gadget p f ls extra t)
      (gadgetAmount w (p+10+extra) f t (ls.map List.length)) := by
  let k := p+10+extra
  let bits := k+log2Ceil (ls.getLast?.getD []).length
  let amt (x : List α × Nat) := layerWeight w k f t (x.1.length,x.2)
  have sum : (ls.zipIdx.reverse.map amt).sum =
      ((ls.map List.length).zipIdx.map (layerWeight w k f t)).sum := by
    simp only [List.zipIdx_map,List.map_reverse,List.sum_reverse,List.map_map]
    rfl
  let op := fun x : List α × Nat =>
    if f != .pw && x.2 == 3 then Verifier.rounds 2 10 else fixedOps (k-4) x.1.length
  let fee := fun x : List α × Nat =>
    if f != .pw && x.2 == 3 then Tariff.copies (Verifier.rounds 2 10) 3
    else Tariff.fixedLayer (k-4) (log2Ceil x.1.length) (Tariff.nextCost x.2 (Tariff.atTargets f t))
  have bills : ∀ i, Earns w (op i) (fee i) (amt i) := by
    rintro ⟨layer,i⟩
    dsimp only [op,fee,amt,layerWeight]
    split
    · exact rounds w (by decide : 0<2) 10 3
    · exact layer_bill w (k-4) layer.length _
  have body := (read w 1 0).append (Earns.constraintRows bills ls.zipIdx.reverse)
  rw [sum,Nat.zero_add] at body
  simp only [gadgetOps,Tariff.gadget,gadgetAmount,tail_index,grindingBits,Fits.workOps,
    ite_true,List.nil_append,List.append_assoc]
  apply Section.start (show 0<bits by dsimp [bits,k]; lia)
  by_cases pw : f=.pw
  · subst f
    simp only [ite_true,List.append_nil,Nat.add_zero]
    apply body.more
    cases ls with
    | nil => contradiction
    | cons x xs =>
      simp only [op,List.zipIdx_cons,List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
      simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false,fixedOps,
        List.getLast?_append,List.getLast?_singleton]
      rfl
  · rw [ite_eq_right pw,ite_eq_right pw,ite_eq_right pw]
    simpa only [List.append_assoc] using! body.append (lastReads w (by decide : 0<8) t)

end MldsaGkr.Census
