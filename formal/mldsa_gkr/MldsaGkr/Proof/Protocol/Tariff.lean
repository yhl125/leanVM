import MldsaGkr.Proof.Protocol.Meter
namespace MldsaGkr.Proof.Protocol

variable {α : Type}
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram

namespace Tariff
def copies (ops : List Op) (n : Nat) := List.replicate ops.length n
def levels : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, k => copies (rounds 2 k) 3 ++ [0,1,0] ++ levels n (k+1)
def product (p : Nat) := [5720*2^p,0] ++ List.replicate 6 0 ++
  Data.productRhos.flatMap fun rho => levels (rho+p) 0
def row (p : Nat) := [14+p+451+5] ++ List.replicate (14+p+1) 0 ++ copies (rounds 4 (14+p)) 4 ++
  copies (Data.rowTemplates.flatMap (fun t => reads (t.columns-t.views)) ++ reads 11) 0
def linear (p : Nat) := [20+p+684] ++ List.replicate (20+p+1) 0 ++ copies (rounds 2 (22+p)) 2 ++
  List.replicate 64 0
def fixedLayer (width gateBits : Nat) := List.replicate productBits 0 ++ [46,0] ++
  copies (rounds 2 width) 3 ++ copies (rounds 3 gateBits) 3 ++ [2,2,2,0]
def gadget (p : Nat) (f : Family) (layers : List (List α)) (extra : Nat) :=
  let k := p+10+extra
  let bits := k+log2Ceil (layers.getLast?.getD []).length
  [bits] ++ List.replicate bits 0 ++ [0] ++
    (layers.zipIdx.reverse.flatMap fun (layer,i) =>
      if f != .pw && i == 3 then copies (rounds 2 10) 3 else fixedLayer (k-4) (log2Ceil layer.length)) ++
    (if f = .pw then [] else List.replicate 8 0)
def family (p : Nat) : Family → List Nat
  | .eightButterflies => gadget p .eightButterflies Data.butterfly 3 | .fourButterflies => gadget p .fourButterflies Data.butterfly 2
  | .oneButterfly => gadget p .oneButterfly Data.butterfly 0 | .pw => gadget p .pw Data.pointwise 0
def keccak (p : Nat) := [p+7] ++ List.replicate (p+7) 0 ++ List.replicate 25 6 ++
  List.replicate (keccakSegmentBits+keccakLaneBits) 0 ++ [0] ++
  (List.replicate keccakDepth (fixedLayer (p+7-4+keccakSegmentBits) keccakLocalBits)).flatten ++
  copies (rounds 2 qkeccakSlotBits) 2 ++ [0] ++ copies (rounds 2 4) 2 ++
  copies (rounds 2 qkeccakSlotBits) 2 ++ List.replicate kBits 0
end Tariff
end MldsaGkr.Proof.Protocol
