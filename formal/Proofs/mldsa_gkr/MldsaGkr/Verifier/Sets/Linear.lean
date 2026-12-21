import MldsaGkr.Verifier.Sets.Gadget
import MldsaGkr.Verifier.Sets.Words

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open MldsaGkr.Bridge.Sets (slots streams ballStart)
open MldsaGkr.Bridge.SignatureHash (slot)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

private def kernelArray (xs : List E) := (eqKernel xs).toArray
private def getE (a : Array E) (i : Nat) := a.getD i 0

def formAt (v : Variant) (bit : Nat → E) (one : E) (t : ConstraintTable)
    (row : Nat) (name : String) (b : Nat) :=
  let f := portForm v t name b
  (if f.1 then one else 0) + sumE (f.2.map fun c =>
    if c < (tableData v t).columns then bit (columnOffset v t row c)
    else if publicBit v t row (c-(tableData v t).columns) then one else 0)

def flatIds : List Nat := [0,7,8,9,10,11,12,13,14,15,16]

-- The first coordinate is the local index in the family. The last 320
-- message bits include the two zero domain bytes and the unused high bits.
def incidence (v : Variant) (bit : Nat → E) (one : E) (id j : Nat) : E := Id.run do
  let a := params v
  let port := formAt v bit one
  let second := slot (ballStart a+1)
  let hint := base v 15 + 8*a.hintOffset
  match id with
  | 0 =>
    let r := j/32
    if r ≥ 256*a.l || j%32 ≥ 20 then return 0
    return port .zd r "f" (j%32) + bit (base v 15+8*a.challengeBytes+20*r+j%32)
  | 7 =>
    let r := j/8
    if r ≥ 256*a.k || j%8 ≥ 4 then return 0
    return bit (base v 17+4*r+j%8) + port .rd r "digit" (j%8)
  | 8 =>
    let r := j/32
    let s := r/512
    let u := r%512
    if s ≥ streams a || u ≥ 336 || j%32 ≥ 23 then return 0
    let q := 24*(u%56)+j%32
    let w := if u < 280 then iw v (8*s+u/56+1) (q/64) else term v s (q/64)
    return port .xa r "v" (j%32) + bit (64*w+q%64)
  | 9 =>
    let r := j/16
    if r ≥ 512*streams a || j%16 ≥ 9 then return 0
    return port .xa r "ord" (j%16) + if r%512 = 0 then 0 else port .xa (r-1) "nxt" (j%16)
  | 10 =>
    if j ≥ 264*8 then return 0
    let w := if j < 1024 then iw v second (1+j/64) else term v (streams a+3) (j/64-16)
    return port .sc (j/8) "y" (j%8) + bit (64*w+j%64)
  | 11 =>
    let r := j/8
    if j%8 ≥ 6 then return 0
    return port .sc r "n" (j%8) + if r = 0 then 0 else port .sc (r-1) "nxt" (j%8)
  | 12 =>
    if j ≥ a.τ then return 0
    return port .sj j "s" 0 + bit (64*second+j)
  | 13 =>
    let r := j/2
    if r ≥ 256*(a.τ+1) then return 0
    return port .sb r "cur" (j%2) + if r < 256 then 0 else port .sb (r-256) "nxt" (j%2)
  | 14 =>
    let r := j%1024/8
    if r ≥ a.ω then return 0
    if j < 1024 then return port .hd r "y" (j%8) + bit (hint+j)
    return port .hd r "py" (j%8) + if r = 0 then 0 else port .hd (r-1) "y" (j%8)
  | 15 =>
    if j ≥ 8*a.k then return 0
    return port .he 0 "e" j + bit (hint+8*a.ω+j)
  | _ =>
    if j ≥ 320 then return 0
    return bit (base v 16+j) + if 16 ≤ j ∧ j < 272 then bit (base v 14+j-16) else 0

def flatTerm (v : Variant) (rhs : Bool) (bit : Nat → E) (theta : Array E) (tau : List E) : E := Id.run do
  let mut total : E := 0
  for id in flatIds do
    let eq := kernelArray (tau.take ((Data.wiringDimensions v).getD id 0))
    let mut acc : E := 0
    for j in [:eq.size] do
      acc := acc + getE eq j * incidence v bit (if rhs then 1 else 0) id j
    total := total + getE theta id * acc
  return total

def outputBase (v : Variant) (m h b : Nat) := base v 1 + 256*(23*(8*m+h)+b)
def auxBase (v : Variant) (m h b : Nat) := base v 2 + 128*(26*(8*m+h)+b)
def quotientBase (v : Variant) (b : Nat) := base v 3 + 2048*b
def boundaryStart (v : Variant) (f : Nat) := 45 + (layout v).openings + 8*f

def boundaryTerm (v : Variant) (rhs : Bool) (bit : Nat → E) (p f : Nat) (pos : List E)
    (theta : Array E) (c : GadgetClaim) (targets : List E) : E := Id.run do
  let a := params v
  let hi := p-4
  let localPt := c.point.drop hi
  let m := sumE c.mu
  let w := c.weights.toArray
  let first := boundaryStart v f
  let posWeight := if rhs then 0 else
    eqEval (c.point.take hi) (pos.drop 4) * dot (eqKernel (pos.take 4)) c.mu
  let atBit := fun off => posWeight * bit off
  let mut total := if rhs then sumE (targets.zipIdx.map fun (t,i) =>
    getE theta (first+i) * (t + getE w 0 * m)) else 0
  if f = 3 then
    if rhs then return total
    let freq := kernelArray (localPt.take 8)
    let row := kernelArray (localPt.drop 8)
    for i in [:row.size] do
      for j in [:freq.size] do
        let mut z : E := 0
        if i < a.k then
          for b in [:23] do
            for k in [:a.l] do
              z := z + getE w (1+23*k+b) * atBit (retained v .ah (256*(i*a.l+k)+j) b)
            for (pi,k) in ((List.range a.l) ++ [a.l+2*a.k, a.l+a.k+i, a.l+i]).zipIdx do
              z := z + getE w (1+23*(a.l+k)+b) * atBit (outputBase v pi 7 b+j)
        for b in [:26] do
          z := z + getE w (1+23*(2*a.l+3)+b) * atBit (quotientBase v b+256*i+j)
        total := total + getE theta first * getE row i * getE freq j * z
  else
    let members := (Data.members v).getD f []
    let ord := kernelArray (localPt.take 7)
    for h in [:8] do
      for (pi,member) in members.zip (eqKernel (localPt.drop 10)) do
        let scale := member * getE theta (first+h)
        for side in [:2] do
          for j in [:128] do
            let s := 2^(7-h)
            let r := (2*(j/s)+side)*s+j%s
            let mut z : E := 0
            for b in [:23] do
              let read := formAt v atBit (if rhs then m else 0)
              let input := if h > 0 then atBit (outputBase v pi (h-1) b+r)
                else if pi < a.l then read .zd (256*pi+r) "zc" b
                else if pi < a.l+a.k then read .rd (256*(pi-a.l)+r) "r" b
                else if pi < a.l+2*a.k then
                  if b < 13 then 0 else atBit (base v 13+256+10*((pi-a.l-a.k)*256+r)+b-13)
                else if b == 0 || b ≥ 13 then read .sb (256*a.τ+r) "cur" (if b ≥ 13 then 1 else 0)
                else 0
              z := z + getE w (1+23*side+b)*input +
                getE w (1+23*(side+2)+b)*atBit (outputBase v pi h b+r)
            if side == 0 then
              for b in [:26] do
                z := z + getE w (93+b)*atBit (auxBase v pi h b+j)
            total := total + scale * getE ord j * z
  return total

def linearAt (v : Variant) (rhs : Bool) (n p : Nat) (d : LeanVM.Protocol.Digest256)
    (k : KeccakResult) (os : List RowOpening) (cs : List (GadgetClaim × List E))
    (tau pos : List E) (theta : Array E) (r : List E) : E := Id.run do
  let z := r.take 6
  let a := r.drop 6
  let y := a.take p
  let wd := kernelArray (a.drop p)
  let ez := kernelArray z
  let wit := kernelArray y
  let bit := fun addr => if rhs then 0 else getE wd (addr/64) * getE ez (addr%64)
  let family := flatTerm v rhs bit theta tau
  let mut acc := if rhs then family else eqEval pos y * family
  for ((c,targets),f) in cs.zipIdx do
    acc := acc + boundaryTerm v rhs bit p f y theta c targets
  for (o,j) in os.zipIdx do
    let value := if rhs then o.value else eqEval o.position y *
      sumE ((eqKernel o.point).zipIdx.map fun (w,l) => w * bit (o.base+l))
    acc := acc + getE theta (45+j)*value
  let wb := sumE ((List.range 64).map fun i => getE ez i * eOfNat (2^i))
  let lit := fun c => if rhs then eOfNat c else 0
  let word := fun i w => if rhs then 0 else wb * getE wit i * getE wd w
  let pv := kernelArray pos
  let inst := kernelArray k.inst
  let permutationHead := kernelArray (tau.take 11)
  let digestLane := kernelArray (tau.take 2)
  for i in [:2^p] do
    for (t,h) in (heads v).zipIdx do
      for l in [:25] do
        let w := getE theta 17 * getE pv i * getE permutationHead (l+32*h)
        acc := acc + w * (word i (iw v t l) + block v n p i t l word lit)
    for t in [:slots (params v)] do
      for l in [:25] do
        acc := acc + getE theta (19+l) * getE inst (i+2^p*t) * output v n p i t l word lit
  for l in [:4] do
    acc := acc + getE theta 18 * getE pv 0 * getE digestLane l *
      (word 0 (term v (streams (params v)+5) l) + lit (d[l]!.toNat))
  if rhs then return acc + dot ((theta.toList.drop 19).take 25) k.out
  return acc

def lincheckFrag (v : Variant) (n p : Nat) (d : LeanVM.Protocol.Digest256) (os : List RowOpening)
    (k : KeccakResult) (cs : List (GadgetClaim × List E)) : VerifierProgram (List E × List E) := do
  grindProofOfWork (grindingBits (20+p+(layout v).linearItems-1))
  let tau ← sampleChallenges 20
  let pos ← sampleChallenges p
  let t ← sampleChallenge
  let theta := (powers t (Data.thetaExponents v).length).toArray
  let run := fun rhs => linearAt v rhs n p d k os cs tau pos theta
  let (r,c) ← sumcheck (run true []) 3 (List.replicate (23+p) none)
  let slices ← readScalars 64
  require (run false r * dot (eqKernel (r.take 6)) slices = c)
  return (r.drop 6,slices)

end MldsaGkr.Verifier.Sets
