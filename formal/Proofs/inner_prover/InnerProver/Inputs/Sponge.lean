import InnerProver.Inputs.Types

namespace MldsaGkr.Prover.Inputs
open Bridge.PhysicalKeccak (iw tw)
open LeanVM.Protocol.KeccakGkr (roundsFrom)

abbrev Words := Array UInt64

def putBytes (ws : Words) (base : Nat) (bytes : Array UInt8) : Words := Id.run do
  let mut out := ws
  for i in [:bytes.size] do
    let j := base/64+i/8
    out := out.set! j (out[j]! ||| (bytes[i]!.toUInt64 <<< (8*(i%8)).toUInt64))
  return out

-- Each sponge has a contiguous run of logical blocks, and one terminal bank.
-- The matrix uses six slots out of every eight. The other two use SignatureHash.slot.
def sponge (ws : Words) (bank start count : Nat) (data : Array UInt8) :
    Words × Array UInt8 := Id.run do
  let rate := if bank < 16 then 168 else 136
  let suffix : UInt8 := if bank < 20 then 0x1f else 1
  let blocks := data.size / rate + 1
  let mut padded := (data.push suffix) ++ Array.replicate (blocks*rate-data.size-1) 0
  let last := padded.size-1
  padded := padded.set! last (padded[last]! ||| 128)
  let mut state : LeanVM.Semantics.KeccakState := Vector.replicate 25 0
  let mut out := ws
  let mut bytes := #[]
  for b in [:count] do
    let t := if bank < 16 then 8*bank+b else Bridge.SignatureHash.slot (start+b)
    if b < blocks then
      for l in [:rate/8] do
        let mut v := state[l]!
        for j in [:8] do
          v := v ^^^ (padded[b*rate+8*l+j]!.toUInt64 <<< (8*j).toUInt64)
        state := state.set! l v
    let mid := roundsFrom 0 12 state
    for l in [:25] do
      out := out.set! (iw t l) state[l]!
      out := out.set! (iw t (25+l)) mid[l]!
    state := roundsFrom 12 12 mid
    if b+1 ≥ blocks then
      for j in [:rate] do
        bytes := bytes.push (state[j/8]! >>> (8*(j%8)).toUInt64).toUInt8
  for l in [:25] do
    out := out.set! (tw bank l) state[l]!
  return (out, bytes)

def digestHead (bytes : Array UInt8) : D32 := Vector.ofFn fun i => bytes[i.val]!

end MldsaGkr.Prover.Inputs
