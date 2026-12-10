import MldsaGkr.Verifier.Rows
import MldsaGkr.Verifier.Gadget
import MldsaGkr.Bridge.ConstraintWiring.Families
import MldsaGkr.Bridge.PhysicalGadgets.Stack
import MldsaGkr.Bridge.PhysicalKeccak.Schedule

namespace MldsaGkr.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open MldsaGkr.Bridge
open ConstraintWiring (WireSource iw term columnOffset)
open PhysicalGadgets (outputBase auxBase quotientBase)

private abbrev sumRange (k : Nat) (f : Nat → E) := (List.range k).foldl (fun s i => s + f i) 0
private def kernelArray (xs : List E) := (eqKernel xs).toArray
private def getE (a : Array E) (i : Nat) := a.getD i 0

private def formAt (bit : Nat → E) (one : E) (t : ConstraintTable) (row : Nat) (f : Form) :=
  (if f.1 then one else 0) + sumE (f.2.map fun c => bit (columnOffset t row c))

private def flatTerm (rhs : Bool) (bit : Nat → E) (theta : Array E) (tau : List E) : E := Id.run do
  let atWireSource := fun source => match source with
    | WireSource.zero => 0
    | .bit offset => bit offset
    | .portBit t r name b => formAt bit (if rhs then 1 else 0) t r (portForm t name b)
  let fs : List (ConstraintWiring.Family × Nat × Nat) :=
    [(.responseBits,0,5),(.highBits,7,3),(.matrixCandidate,8,5),(.matrixCounter,9,4),(.challengeByte,10,3),(.challengeCounter,11,3),
     (.signBit,12,0),(.challengeRecurrence,13,1),(.hintIndex,14,3),(.hintEndpoint,15,3),(.messagePrefix,16,0)]
  let mut total : E := 0
  for (f,id,low) in fs do
    let eq := kernelArray (tau.take (Data.wiringDimensions.getD id 0))
    let mut v : E := 0
    for j in [:eq.size] do
      let r := j / 2^low
      let b := j % 2^low
      if f.active r b then
        let (a,c) := f.pins r b
        v := v + getE eq j * (atWireSource a + atWireSource c)
    total := total + getE theta id * v
  return total

private def boundaryTerm (rhs : Bool) (bit : Nat → E) (p f : Nat) (pos : List E)
    (theta : Array E) (c : GadgetClaim) (targets : List E) : E := Id.run do
  let hi := p-4
  let localPt := c.point.drop hi
  let m := sumE c.mu
  let w := c.weights.toArray
  let first := 660 + 8*f
  let posWeight := if rhs then 0 else
    eqEval (c.point.take hi) (pos.drop 4) * dot (eqKernel (pos.take 4)) c.mu
  let atBit := fun off => posWeight * bit off
  let mut total := if rhs then sumE (targets.zipIdx.map fun (t,i) =>
    getE theta (first+i) * (t + getE w 0 * m)) else 0
  if f = 3 then
    if rhs then return total
    let freq := kernelArray (localPt.take 8)
    let row := kernelArray (localPt.drop 8)
    for l in [:row.size] do
      for j in [:freq.size] do
        let a := getE theta first * getE row l * getE freq j
        let mut v : E := 0
        for b in [:23] do
          for k in [:4] do
            v := v + getE w (1+23*k+b) * atBit (columnOffset .ah (256*(4*l+k)+j) b)
              + getE w (1+23*(4+k)+b) * atBit (outputBase k 7 b + j)
          for (k,pi) in [(8,12),(9,8+l),(10,4+l)] do
            v := v + getE w (1+23*k+b) * atBit (outputBase pi 7 b+j)
        for b in [:26] do
          v := v + getE w (254+b) * atBit (quotientBase b + 256*l+j)
        total := total + a*v
  else
    let members := if f = 0 then [0,1,2,3,8,9,10,11] else if f = 1 then [4,5,6,7] else [12]
    let ord := kernelArray (localPt.take 7)
    for h in [:8] do
      for (pi, member) in members.zip (eqKernel (localPt.drop 10)) do
        let a := member * getE theta (first+h)
        for side in [:2] do
          for j in [:128] do
            let s := 2^(7-h)
            let r := (2*(j/s)+side)*s+j%s
            let mut v : E := 0
            for b in [:23] do
              let input := if h > 0 then atBit (outputBase pi (h-1) b+r)
                else if 8 ≤ pi && pi < 12 then
                  if b < 13 then 0 else atBit (Records.Field.pk.base + 256 + 10*((pi-8)*256+r)+b-13)
                else
                  let read := fun t row name i =>
                    formAt atBit (if rhs then m else 0) t row (portForm t name i)
                  if pi < 4 then read .zd (256*pi+r) "zc" b
                  else if pi < 8 then read .rd (256*(pi-4)+r) "r" b
                  else if b == 0 || b ≥ 13 then read .sb (256*39+r) "cur" (if b ≥ 13 then 1 else 0)
                  else 0
              v := v + getE w (1+23*side+b)*input +
                getE w (1+23*(side+2)+b)*atBit (outputBase pi h b+r)
            if side == 0 then
              for b in [:26] do
                v := v + getE w (93+b)*atBit (auxBase pi h b+j)
            total := total + a * getE ord j * v
  return total

/-- Each native block lane consists of at most one stack word and one public constant.
    The addresses here are local word addresses before interleaving positions. -/
private def block (n p i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) : E := Id.run do
  let raw := fun (f : Records.Field) k => word i (f.base/64+k)
  let b := 2*(t/8) + t%8 - 6
  if t%8 < 6 then
    if t%8 != 0 then return 0
    if l < 4 then return raw .pk l
    if l = 4 then return lit ((t/8)%4 + (t/32)*256 + 31*65536)
    return if l = 20 then lit (2^63) else 0
  if l ≥ 17 then return 0
  if b < 10 then
    let off := 17*b+l
    if off < 164 then return raw .pk off
    if b = 9 && l = 11 then return lit 31
    return if b = 9 && l = 16 then lit (2^63) else 0
  if b = 10 then
    if l < 8 then return word i (term 16 l)
    if l < 13 then return word i (1783296/64 + l-8) + (if l = 12 then lit (31*65536) else 0)
    return if l = 16 then lit (2^63) else 0
  if b < 18 then
    let off := 17*(b-11)+l
    if off < 8 then return word i (term 17 off)
    if off < 104 then return word i (1318912/64 + off-8)
    if off = 104 then return lit 31
    return if b = 17 && l = 16 then lit (2^63) else 0
  if b = 18 then
    if l < 4 then return raw .sig l
    if l = 4 then return lit 31
    return if l = 16 then lit (2^63) else 0
  if 20 ≤ b && b ≤ 30 then
    let off := 17*(b-20)+l
    if off = 0 then return lit 0x656c2f6173646c6d
    if off = 1 then return lit (StatementLeaf.indexWord (i < n) i).toNat
    if off < 166 then return raw .pk (off-2)
    if off < 170 then return raw .msg (off-166)
    if off < 174 then return raw .sig (off-170)
    if off = 174 then return lit 1
    return if off = 186 then lit (2^63) else 0
  if b = 31 then
    if l = 0 then return lit (if i = 0 then 0x74732f6173646c6d else 0x6f6e2f6173646c6d)
    if l = 1 then return lit (if i = 0 then 0x00000031762f746d else 0x00000031762f6564)
    if l = 16 then return lit (2^63)
    if i = 0 then
      if l = 2 then return lit (n + p*2^32)
      if l = 3 || l = 8 then return lit 1
      if l < 8 then return word 1 (term 21 (l-4))
    else
      if l < 10 then
        let child := 2*i+(l-2)/4
        return word (child % 2^p) (term (if child < 2^p then 21 else 20) ((l-2)%4))
      if l = 10 then return lit 1
  return 0

private def output (n p i t l : Nat) (word : Nat → Nat → E) (lit : Nat → E) : E := Id.run do
  if t%8 < 6 then return word i (if t%8 < 5 then iw (t+1) l else term (t/8) l)
  let b := 2*(t/8)+t%8-6
  if b = 17 && l < 4 then return word i (Records.Field.sig.base/64+l)
  if let some e := [(9,16),(10,17),(17,18),(19,19),(30,20),(31,21)].lookup b then
    return word i (term e l)
  let next := SignatureHash.slot (b+1)
  return word i (iw next l) + (if b = 18 then 0 else block n p i next l word lit)

private def linearAt (rhs : Bool) (n p : Nat) (d : LeanVM.Protocol.Digest256)
    (k : KeccakResult) (os : List RowOpening) (cs : List (GadgetClaim × List E))
    (tau pos : List E) (theta : Array E) (r : List E) : E := Id.run do
  let z := r.take 6
  let a := r.drop 6
  let y := a.take p
  let wd := kernelArray (a.drop p)
  let ez := kernelArray z
  let wit := kernelArray y
  let bit := fun addr => if rhs then 0 else getE wd (addr/64) * getE ez (addr%64)
  let family := flatTerm rhs bit theta tau
  let mut acc := if rhs then family else eqEval pos y * family
  for ((c,targets),f) in cs.zipIdx do
    acc := acc + boundaryTerm rhs bit p f y theta c targets
  for (o,j) in os.zipIdx do
    let v := if rhs then o.value else eqEval o.position y *
      sumE ((eqKernel o.point).zipIdx.map fun (v,l) => v * bit (o.base+l))
    acc := acc + getE theta (45+j)*v
  let wb := sumRange 64 fun i => getE ez i * eOfNat (2^i)
  let lit := fun c => if rhs then eOfNat c else 0
  let word := fun i w => if rhs then 0 else wb * getE wit i * getE wd w
  let pv := kernelArray pos
  let inst := kernelArray k.inst
  let permutationHead := kernelArray (tau.take 10)
  let digestLane := kernelArray (tau.take 2)
  for i in [:2^p] do
    let heads := (List.range 16).map (8*·) ++ [0,10,11,18,20,31].map SignatureHash.slot
    for (t,h) in heads.zipIdx do
      for l in [:25] do
        let w := getE theta 17 * getE pv i * getE permutationHead (l+32*h)
        acc := acc + w * (word i (iw t l) + block n p i t l word lit)
    for t in [:128] do
      for l in [:25] do
        acc := acc + getE theta (19+l) * getE inst (i+2^p*t) * output n p i t l word lit
  for l in [:4] do
    acc := acc + getE theta 18 * getE pv 0 * getE digestLane l * (word 0 (term 21 l) + lit (d[l]!.toNat))
  let mid := k.mid
  if rhs then
    return acc + dot ((theta.toList.drop 19).take 25) k.out + getE theta 44 * mid.value
  return acc + getE theta 44 * wb * eqEval mid.point (a.take mid.point.length) *
    prodE ((a.drop mid.point.length).map (1+·))

def lincheckFrag (n p : Nat) (d : LeanVM.Protocol.Digest256) (os : List RowOpening)
    (k : KeccakResult) (cs : List (GadgetClaim × List E)) : VerifierProgram (List E × List E) := do
  grindProofOfWork (grindingBits (20+p+685-1))
  let tau ← sampleChallenges 20
  let pos ← sampleChallenges p
  let t ← sampleChallenge
  let theta := (powers t Data.thetaExponents.length).toArray
  let run := fun rhs => linearAt rhs n p d k os cs tau pos theta
  let (r,c) ← sumcheck (run true []) 3 (List.replicate (22+p) none)
  let slices ← readScalars 64
  require (run false r * dot (eqKernel (r.take 6)) slices = c)
  return (r.drop 6,slices)

end MldsaGkr.Verifier
