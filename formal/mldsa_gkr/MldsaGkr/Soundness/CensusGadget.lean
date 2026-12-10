import MldsaGkr.Soundness.CensusFront

namespace MldsaGkr.Census

variable {α : Type}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option maxRecDepth 8192

def layerAmount (w : Weight) (width gates : Nat) :=
  w (grindingBits 46) 46 + width*w 0 3 + gates*w 0 3 + w 0 2

private theorem layer_bill (w : Weight) (width gates : Nat) :
    Earns w (reads productBits ++ Fits.workOps (grindingBits (productBits-1)) ++ [.draw] ++
        Verifier.rounds 2 width ++ Verifier.rounds 3 gates ++ reads 3 ++ [.draw])
      (Tariff.fixedLayer width gates) (layerAmount w width gates) := by
  have head : Earns w (reads productBits ++ Fits.workOps (grindingBits (productBits-1)) ++
      [.draw]) (List.replicate productBits 0 ++ [46,0]) (w (grindingBits 46) 46) := by
    simpa only [List.append_assoc,Nat.zero_add] using!
      (read w productBits 0).append
        (pay w (by decide : 0<1) (positive_work (by decide : 8<46)) 46 0)
  have tail : Earns w (reads 3 ++ [.draw]) [2,2,2,0] (w 0 2) := ⟨rfl,fun _ => rfl⟩
  rw [List.append_assoc _ (reads 3)]
  exact head.append (rounds w (by decide : 0<2) width 3)
    |>.append (rounds w (by decide : 0<3) gates 3) |>.append tail

def keccakAmount (w : Weight) (p : Nat) :=
  w (grindingBits (p+7)) (p+7) + w 0 6 +
  keccakDepth * layerAmount w (p+7-4+keccakSegmentBits) keccakLocalBits +
  qkeccakSlotBits*w 0 2 + 4*w 0 2 + qkeccakSlotBits*w 0 2

theorem keccak_bill (w : Weight) {p : Nat} (lo : 4≤p) :
    Earns w (keccakOps p) (Tariff.keccak p) (keccakAmount w p) := by
  have h := pay w (by lia : 0<p+7) (positive_work (by lia : 8<p+7)) (p+7) 0
  have coord := reads_draws w (by decide : 0<25) (by decide : 0<keccakSegmentBits+keccakLaneBits) 6 0
  have layers := (layer_bill w (p+7-4+keccakSegmentBits) keccakLocalBits).iterate keccakDepth
  have pair := rounds w (by decide : 0<2) qkeccakSlotBits 2
  have chain := h.append coord |>.append (read w 1 0) |>.append layers
    |>.append pair |>.append (read w 1 0) |>.append (rounds w (by decide : 0<2) 4 2)
    |>.append pair |>.append (read w kBits 0)
  simpa only [Tariff.keccak,keccakOps,keccakAmount,keccakLayerOps,draws,List.replicate_add,
    List.replicate_one,List.append_assoc,List.cons_append,List.nil_append,Nat.add_zero] using chain

def layerWeight (w : Weight) (k : Nat) (f : Family) (x : Nat × Nat) :=
  if f != .pw && x.2 == 3 then 10*w 0 3 else layerAmount w (k-4) (log2Ceil x.1)

def gadgetAmount (w : Weight) (k : Nat) (f : Family) (widths : List Nat) :=
  let start := k+log2Ceil (widths.getLast?.getD 0)
  w (grindingBits start) start + (widths.zipIdx.map (layerWeight w k f)).sum

theorem gadget_bill (w : Weight) (p : Nat) (f : Family) (ls : List (List α)) (extra : Nat) :
    Earns w (gadgetOps p f ls extra) (Tariff.gadget p f ls extra)
      (gadgetAmount w (p+10+extra) f (ls.map List.length)) := by
  let k := p+10+extra
  let bits := k+log2Ceil (ls.getLast?.getD []).length
  have high : 8<bits := by dsimp [k,bits]; lia
  have head := (pay w (show 0<bits by lia) (positive_work high) bits 0).append (read w 1 0)
  have lastWidth : ((ls.map List.length).getLast?).getD 0 = (ls.getLast?.getD []).length := by
    rw [List.getLast?_map]
    cases ls.getLast? <;> rfl
  let amt (x : List α × Nat) := layerWeight w k f (x.1.length,x.2)
  have sum : (ls.zipIdx.reverse.map amt).sum =
      ((ls.map List.length).zipIdx.map (layerWeight w k f)).sum := by
    simp only [List.zipIdx_map,List.map_reverse,List.sum_reverse,List.map_map]
    rfl
  simp only [gadgetOps,Tariff.gadget,gadgetAmount,lastWidth]
  rw [← sum]
  refine (head.append (Earns.constraintRows (v:=amt) ?_ _)).append (b:=0) ?_
  · rintro ⟨layer,i⟩
    dsimp only [amt,layerWeight]
    split
    · exact rounds w (by decide : 0<2) 10 3
    · exact layer_bill w (k-4) (log2Ceil layer.length)
  · split
    · exact .empty _
    · exact read w 8 0

end MldsaGkr.Census
