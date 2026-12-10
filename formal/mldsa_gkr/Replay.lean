import MldsaGkr.Verifier.Compiled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Semantics MldsaGkr

private structure Calls where
  hashes : Nat := 0
  duplex : Nat := 0
  hashBlocks : Nat := 0

private def permute (s : KeccakState) : StateM Calls KeccakState := do
  modify fun c => { c with duplex := c.duplex + 1 }
  return keccakF1600 s

private def hashBytes (bytes : List UInt8) : StateM Calls Digest256 := do
  modify fun c => { c with hashes := c.hashes + 1 }
  keccak256With (fun s => do
    modify fun (c : Calls) => { c with hashBlocks := c.hashBlocks + 1 }
    return keccakF1600 s) bytes

def main (args : List String) : IO UInt32 := do
  let [count, digestPath, proofPath] := args.take 3 | throw (IO.userError "expected count, digest and proof files")
  unless args.drop 3 == [] || args.drop 3 == ["--counts"] do throw (IO.userError "unknown replay option")
  let some n := count.toNat? | throw (IO.userError "invalid count")
  let bytes ← IO.FS.readBinFile digestPath
  unless bytes.size == 32 do throw (IO.userError "the statement digest must be 32 bytes")
  let digest : Digest256 := Vector.ofFn fun i => littleEndianLane bytes.toList i
  let iv : Digest256 := #v[0x4caf42d567f16411, 0x281abb36b0b37d6e,
    0x22158a6e4927553b, 0xe9a0f39ce10d2aeb]
  let proof ← IO.FS.readBinFile proofPath
  let replay : StateM Calls Bool := do
    let seed ← permute (seedInput iv digest)
    runProofWithHash hashBytes permute (MldsaGkr.Verifier.program n (generated (depth n)) digest) seed proof.toList
  let (ok, calls) := replay.run {}
  IO.println (if ok then "accept" else "reject")
  if args.drop 3 == ["--counts"] then
    IO.println s!"{calls.hashes} {calls.duplex} {calls.hashBlocks}"
  return if ok then 0 else 1
