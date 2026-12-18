import MldsaGkr.Verifier.Front

namespace MldsaGkr.Verifier
open LeanVM (log2Ceil)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

inductive Family | eightButterflies | fourButterflies | oneButterfly | pw deriving DecidableEq

structure GadgetClaim where
  value : E
  mu : List E
  point : List E
  weights : List E

private abbrev Gate := List Nat × List Nat × List Nat

private def scatter (weights : Array E) (indices : List Nat) (w : E) : Array E :=
  indices.foldl (fun a i => a.modify i (· + w)) weights

def fixedLayer (width : Nat) (gates : List Gate) (c : GadgetClaim) :
    VerifierProgram GadgetClaim := do
  let product ← readScalars productBits
  let projected := sumE (product.zipIdx.map fun (v, j) =>
    v * sumE ((c.mu.zip rmfeProject).filterMap fun (w, m) =>
      if m.testBit j then some w else none))
  require (projected = c.value)
  grindProofOfWork (grindingBits (productBits - 1))
  let s := keccakLayerPoint (← sampleChallenge)
  let mu := keccakInstanceWeights s
  let (point, claim) ← sumcheck (polyEval product s) 3 (c.point.map some)
  let (localPoint, claim) ← sumcheck claim 4 (List.replicate (log2Ceil gates.length) none)
  let z ← readScalar
  let x ← readScalar
  let y ← readScalar
  let eq := eqKernel localPoint
  require (dot eq c.weights * (sumE mu * z + x*y) = claim)
  grindProofOfWork (grindingBits 2)
  let β ← sampleChallenge
  let weights := (gates.zip eq).foldl (fun a (g, w) =>
    scatter (scatter (scatter a g.1 w) g.2.1 (w*β)) g.2.2 (w*β*β)) (Array.replicate width 0)
  return ⟨z + β*(x + β*y), mu, point, weights.toList⟩

def selectionLayer (p width : Nat) (c : GadgetClaim) : VerifierProgram GadgetClaim := do
  let lo := p - 4
  let (u, value) ← sumcheck c.value 3 (((c.point.drop lo).take 10).map some)
  let bins := (Data.slotOrder.zip (eqKernel u)).foldl
    (fun a (i, w) => a.modify i (· + w)) (Array.replicate 256 (0 : E))
  let addTaps := fun (weights : Array E) (taps : List (Nat × Nat)) (scale : E) =>
    taps.foldl (fun a (j, i) => a.modify i (· + scale * c.weights.getD j 0)) weights
  let fixed := addTaps (Array.replicate width 0) Data.fixed 1
  let weights := Data.selectionColumns.foldl (fun a (mask, taps) =>
    let coeff := sumE (bins.toList.zipIdx.filterMap fun (v, j) =>
      if mask.testBit j then some v else none)
    addTaps a taps coeff) fixed
  return { c with value, point := c.point.take lo ++ u ++ c.point.drop (lo + 10),
                  weights := weights.toList }

def gadgetWith (p : Nat) (f : Family) (layers : List (List Gate)) (inputs extra : Nat) :
    VerifierProgram (GadgetClaim × List E) := do
  let k := p + 10 + extra
  let width := (layers.getLast?.getD []).length
  let bits := k + log2Ceil width
  grindProofOfWork (grindingBits bits)
  let start ← sampleChallenges bits
  let w := (eqKernel (start.drop k)).take width
  let c : GadgetClaim := ⟨sumE w, eqKernel (start.take 4), (start.take k).drop 4, w⟩
  let value ← readScalar
  require (value = c.value)
  let widths := inputs :: layers.map List.length
  let c ← (layers.zipIdx.reverse).foldlM (fun c (layer, i) =>
    let prev := widths.getD i 0
    if f != .pw && i == 3 then selectionLayer p prev c else fixedLayer prev layer c) c
  if f = .pw then return (c, [c.value])
  let targets ← readScalars 8
  require (dot (eqKernel ((c.point.drop (p-4+7)).take 3)) targets = c.value)
  return (c, targets)

def gadgetFrag (p : Nat) (f : Family) : VerifierProgram (GadgetClaim × List E) :=
  match f with
  | .pw => gadgetWith p f Data.pointwise Data.pointwiseInputs 0
  | .eightButterflies => gadgetWith p f Data.butterfly Data.butterflyInputs 3
  | .fourButterflies => gadgetWith p f Data.butterfly Data.butterflyInputs 2
  | .oneButterfly => gadgetWith p f Data.butterfly Data.butterflyInputs 0

end MldsaGkr.Verifier
