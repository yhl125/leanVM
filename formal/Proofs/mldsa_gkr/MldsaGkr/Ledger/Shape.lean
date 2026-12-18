import Lean

namespace MldsaGkr.Ledger

def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

inductive Family where
  | eightButterflies | fourButterflies | oneButterfly | pw

def familyLabel : Family → String
  | .eightButterflies => "eight butterflies"
  | .fourButterflies => "four butterflies"
  | .oneButterfly => "one butterfly"
  | .pw => "pointwise"

private def bfSlotBits : Nat := ceilLog2 (128 * 8)

def familyK (f : Family) (p : Nat) : Nat :=
  p + match f with
    | .eightButterflies => bfSlotBits + ceilLog2 8
    | .fourButterflies => bfSlotBits + ceilLog2 4
    | .oneButterfly => bfSlotBits
    | .pw => ceilLog2 (4 * 256)

private def liveWidths : Family → List Nat
  | .pw => [340, 2865, 1112, 759, 522, 364, 261, 190, 146, 116, 94, 87, 51]
  | _ => [128, 167, 227, 234, 236, 236, 194, 146, 74]

private def isSelection (f : Family) (level : Nat) : Bool :=
  match f with
  | .pw => false
  | _ => level == 4

private def choose2 (n : Nat) : Nat := n * (n - 1) / 2
private def treeDepths (p : Nat) : List Nat := [13, 9, 7, 12, 6, 10].map (p + ·)
private def packBits : Nat := 4
private def embeddingDegree : Nat := 2 * (2 * 23)

def frontMoves (p : Nat) : List (String × (Nat × Nat)) :=
  let depths := treeDepths p
  let stackBits := 16 + p
  let rowBits := 14 + p
  let rowConstraints := 167 + 102 + 33 + 27 + 13 + 74 + 35
  let productCap := max (16 * 336 + 264 + 80) (4096 + 39 + 1024)
  let keccakInstance := p + 7
  let keccakLayers := 12
  let keccakSlotBits := ceilLog2 (2 * 25)
  [ ("PRODUCT beta", productCap * 2 ^ p, 1),
    ("PRODUCT normalized round", 3, (depths.map choose2).sum),
    ("PRODUCT child y", 1, depths.sum-1),
    ("last PRODUCT y, row tau and alpha", 1 + (rowBits + rowConstraints + depths.length - 1), 1),
    ("row constraints quartic", 4, rowBits),
    ("Keccak instance", keccakInstance, 1),
    ("Keccak lane and segment", 1 + ceilLog2 25, 1),
    ("Keccak RMFE s", embeddingDegree, keccakLayers),
    ("Keccak normalized pack/segment", 3, keccakLayers * (keccakInstance - packBits + 1)),
    ("Keccak position", 3, keccakLayers * ceilLog2 1600),
    ("Keccak operand beta", 4, keccakLayers),
    ("Keccak opening step", 2, keccakInstance),
    ("Keccak opening slot", 2, keccakSlotBits),
    ("linear constraints quadratic", 2, 6 + stackBits) ]

/-- No prover message separates the final pointwise operand from the linear checks. -/
def operand (p : Nat) (f : Family) (i : Nat) : Nat :=
  match f with
  | .pw => if i = 0 then 2 + (20 + p + 684) else 2
  | _ => 2

def familyMoves (p : Nat) (f : Family) : List (String × (Nat × Nat)) :=
  let k := familyK f p
  let widths := liveWidths f
  let familyPrefix := familyLabel f ++ " "
  (familyPrefix ++ "start", k + ceilLog2 (widths.getLast?.getD 0), 1) ::
    widths.zipIdx.flatMap fun (width, index) =>
      let level := index + 1
      let label := familyPrefix ++ "L" ++ toString level ++ " "
      if isSelection f level then
        [(label ++ "selection coordinate", 3, bfSlotBits)]
      else
        [ (label ++ "RMFE s", embeddingDegree, 1),
          (label ++ "normalized pack", 3, k - packBits),
          (label ++ "position", 3, ceilLog2 width),
          (label ++ "operand beta", operand p f index, 1) ]

end MldsaGkr.Ledger
