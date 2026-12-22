import InnerProver.Inputs.Pack

namespace MldsaGkr.Prover
open Inputs Bridge.StatementTree

def buildStack (n : Nat) (b : Batch n) : Option (WordStack n) := do
  guard (1 ≤ n && n ≤ 2^24)
  let size := 2 ^ depth n
  let mut rows := Array.emptyWithCapacity size
  let mut heap := Array.replicate size (Vector.replicate 32 (0 : UInt8))
  for i in [:size] do
    let x := if h : i < n then b ⟨i,h⟩ else padding
    let ws ← pack x
    let (ws, bytes) := sponge ws 20 20 11 (leaf (i < n) i (record x))
    heap := heap.push (digestHead bytes)
    rows := rows.push ws
  for j in [:size] do
    let i := size-1-j
    let data := if i == 0 then header n (depth n) heap[1]! else node heap[2*i]! heap[2*i+1]!
    let (ws, bytes) := sponge rows[i]! 21 31 1 data
    heap := heap.set! i (digestHead bytes)
    rows := rows.set! i ws
  -- The view transposes on lookup and includes the zero tail to 65536 words per position.
  return fun a => ((rows[a.val%size]!).getD (a.val/size) 0).toBitVec

def Hstack (n : Nat) (b : Batch n) : Prop :=
  ∃ g, buildStack n b = some g ∧ Good n (statement b) g

end MldsaGkr.Prover
