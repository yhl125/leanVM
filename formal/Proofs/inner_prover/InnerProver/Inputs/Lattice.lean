import InnerProver.Inputs.Sponge

namespace MldsaGkr.Prover.Inputs
open MLDSA.Spec

abbrev Poly := Array Nat

structure Transform where
  layers : Array Poly
  aux : Array Poly
  deriving Inhabited

def zetas : Poly := Array.ofFn (n := 256) fun i =>
  ((1753 : Zq) ^ BitRev8 i.val).val

-- Arithmetic.butterfly, with the quotient and two flags in stack order.
def forward (src : Poly) : Transform := Id.run do
  let mut layers := #[src]
  let mut aux := #[]
  for h in [:8] do
    let half := 128 >>> h
    let mut next := layers[h]!
    let mut flags := #[]
    for j in [:128] do
      let lo := 2*half*(j/half)+j%half
      let a := next[lo]!
      let prod := next[lo+half]! * zetas[2^h+j/half]!
      let t := prod % q
      next := next.set! lo ((a+t)%q)
      next := next.set! (lo+half) ((q+a-t)%q)
      flags := flags.push ((prod+a)/q + (((a+t)/q) <<< 24) + ((decide (a<t)).toNat <<< 25))
    layers := layers.push next
    aux := aux.push flags
  return ⟨layers, aux⟩

def inverse (src : Poly) : Poly := Id.run do
  let mut x := src
  let mut idx := 256
  for h in [:8] do
    let half := 2^h
    for block in [:128/half] do
      let start := block*2*half
      idx := idx-1
      for j in [start:start+half] do
        let a := x[j]!
        let b := x[j+half]!
        x := x.set! j ((a+b)%q)
        x := x.set! (j+half) ((q+b-a)*zetas[idx]!%q)
  return x.map (fun a => a*8347681%q)

structure Position where
  z : IntPolyVec 4
  hints : Hint
  matrix : Poly
  candidates : Poly
  ball : Array UInt8
  ranks : Poly
  cells : Array IntPoly
  transforms : Array Transform
  quotients : Poly
  digits : Array UInt8

-- Keep all candidates for the acceptance rows, including those after the 256th hit.
def matrixSamples (ws : Words) (rho : Bytes) : Option (Words × Poly × Poly) := do
  let mut out := ws
  let mut matrix := #[]
  let mut candidates := #[]
  for s in [:16] do
    let seed := rho.data ++ #[(s%4).toUInt8, (s/4).toUInt8]
    let (updated, bytes) := sponge out s 0 6 seed
    out := updated
    let mut hits := 0
    for j in [:336] do
      let a := bytes[3*j]!
      let b := bytes[3*j+1]!
      let c := bytes[3*j+2]!
      candidates := candidates.push (a.toNat + 256*b.toNat + 65536*(c.toNat%128))
      if let some v := Bridge.RejectionPrefix.decode (a,b,c) then
        if hits < 256 then matrix := matrix.push v.val
        hits := hits+1
    guard (256 ≤ hits)
  return (out, matrix, candidates)

def ballTrace (bytes : Array UInt8) : Option (Poly × Array IntPoly) := do
  let signs := BytesToBits ⟨bytes.extract 0 8⟩
  let mut st : Bridge.BallPrefix.State := ⟨0, (bytes.extract 8 272).toList, Vector.replicate 256 0⟩
  let mut ranks := #[]
  let mut cells := #[st.coeffs]
  for i in [217:256] do
    st ← Bridge.BallPrefix.place signs st i
    ranks := ranks.push bytes[7+st.cursor]!.toNat
    cells := cells.push st.coeffs
  return (ranks, cells)

def position (x : Signed) : Option (Words × Position) := do
  let pk : Bytes := ⟨x.pk.toArray⟩
  let (rho, t1) ← pkDecode pk
  let (challenge, z, hints) ← sigDecode ⟨x.sig.toArray⟩
  let zr := z.map toRq
  guard (vectorInfinityNorm zr < γ₁-β)
  let (ws, matrix, candidates) ← matrixSamples (Array.replicate 43026 0) rho
  let (ws, ball) := sponge ws 19 18 2 challenge.data
  let (ranks, cells) ← ballTrace ball
  let mut ts := Array.replicate 13 (default : Transform)
  for i in [:4] do
    ts := ts.set! i (forward (zr[i]!.toArray.map ZMod.val))
    ts := ts.set! (8+i) (forward ((scaleT1 t1[i]!).toArray.map ZMod.val))
  ts := ts.set! 12 (forward ((toRq cells[39]!).toArray.map ZMod.val))
  let mut quotients := #[]
  for i in [:4] do
    let mut y := #[]
    for f in [:256] do
      -- Arithmetic.pointwise uses Euclidean division even for negative differences.
      let mut sum := 0
      for j in [:4] do
        sum := sum + matrix[(4*i+j)*256+f]! * (ts[j]!.layers[8]!)[f]!
      let diff : Int := (sum : Int) - ((ts[12]!.layers[8]!)[f]! * (ts[8+i]!.layers[8]!)[f]! : Nat)
      quotients := quotients.push ((q : Int) + diff/q).toNat
      y := y.push (diff%q).toNat
    let w := forward (inverse y)
    guard (w.layers[8]! == y)
    ts := ts.set! (4+i) w
  let high : IntPolyVec 4 := Vector.ofFn fun i => Vector.ofFn fun j =>
    UseHint hints[i][j] ((ts[4+i.val]!.layers[0]!)[j.val]! : Zq)
  let digits := (w1Encode high).data
  let (ws, tr) := sponge ws 16 0 10 pk.data
  let (ws, mu) := sponge ws 17 10 1 (tr.extract 0 64 ++ #[0,0] ++ x.msg.toArray)
  let (ws, check) := sponge ws 18 11 7 (mu.extract 0 64 ++ digits)
  guard (check.extract 0 32 == challenge.data)
  return (ws, ⟨z, hints, matrix, candidates, ball, ranks, cells, ts, quotients, digits⟩)

end MldsaGkr.Prover.Inputs
