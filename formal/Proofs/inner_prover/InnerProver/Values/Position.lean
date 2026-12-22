import InnerProver.Values.Bank
import InnerProver.Values.Challenge

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs

-- Split the generator at the two table loops, preserving its Option control flow.
def seedLoop (zr : PolyVec 4) (t1 : IntPolyVec 4) : Option Bank :=
  forIn [:4] (Array.replicate 13 (default : Transform)) fun i ts =>
    pure (.yield (startStep zr t1 ts i))

private def solveLoop (matrix : Poly) (i : Nat) (state : Work) : Option (ForInStep Work) := do
  let ts := state.1
  let mut quotients := state.2
  let mut y := #[]
  for f in [:256] do
    let mut sum := 0
    for j in [:4] do
      sum := sum + matrix[(4*i+j)*256+f]! * (ts[j]!.layers[8]!)[f]!
    let diff : Int := (sum : Int) - ((ts[12]!.layers[8]!)[f]! * (ts[8+i]!.layers[8]!)[f]! : Nat)
    quotients := quotients.push ((q : Int) + diff/q).toNat
    y := y.push (diff%q).toNat
  let w := forward (inverse y)
  guard (w.layers[8]! == y)
  return .yield (ts.set! (4+i) w,quotients)

theorem solveLoop_eq (matrix : Poly) (i : Nat) (st : Work) :
    solveLoop matrix i st = ForInStep.yield <$> solve matrix st i := by
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  simp only [solveLoop,Std.Legacy.Range.forIn_eq_forIn_range',length,
    List.forIn_pure_yield_eq_foldl,pure_bind]
  unfold solve freqStep diff dot
  simp only [bind_pure_comp,Functor.map_map]

def hashChain (w : Words) (x : Signed) (digits : Array UInt8) :=
  let (w,tr) := sponge w 16 0 10 x.pk.toArray
  let (w,mu) := sponge w 17 10 1 (tr.extract 0 64 ++ #[0,0] ++ x.msg.toArray)
  sponge w 18 11 7 (mu.extract 0 64 ++ digits)

def finish (x : Signed) (d : Decoded) (m c : Poly) (b : Words × Array UInt8)
    (r : Poly) (cells : Array IntPoly) (st : Work) : Option (Words × Position) := do
  let digits := (w1Encode (high d.hints st.1)).data
  let (w,check) := hashChain b.1 x digits
  guard (check.extract 0 32 == d.challenge.data)
  return (w,⟨d.z,d.hints,m,c,b.2,r,cells,st.1,st.2,digits⟩)

def runBank (m : Poly) (cells : Array IntPoly) (seed : Bank) :=
  forIn [:4] (seed.set! 12 (forward (vals (toRq cells[39]!))), (#[] : Poly)) (solveLoop m)

def positionModel (x : Signed) : Option (Words × Position) := do
  let (rho,t1) ← pkDecode (pk x)
  let (ch,z,hints) ← sigDecode (sig x)
  let d : Decoded := ⟨rho,t1,ch,z,hints⟩
  guard (vectorInfinityNorm (z.map toRq) < γ₁-β)
  let (w,m,c) ← matrixSamples (Array.replicate 43026 0) rho
  let (w,v) := sponge w 19 18 2 ch.data
  let (r,cells) ← ballTrace v
  let seed ← seedLoop (z.map toRq) t1
  let st ← runBank m cells seed
  finish x d m c (w,v) r cells st

theorem position_eq (x : Signed) : position x = positionModel x := by
  rfl

theorem digits_size (a : IntPolyVec k) : (w1Encode a).size = 768 := by
  have e := Rows.Packing.total_bits a
  rw [← Rows.Packing.w1_bits a,MLDSA.Lemmas.ZEncoding.size_bytesToBits] at e
  omega

theorem hash_check {x : Signed} {d : Decoded} (h : Accepted x d) (w : Words) :
    (hashChain w x (w1Encode d.high).data).2.extract 0 32 = d.challenge.data := by
  have len (a : Bytes) : (SHAKE256 a 64).size = 64 := bytes_size (shakeInit 136 (BytesToBits a)) _
  let u : Bytes := SHAKE256 (pk x) 64 ++ ⟨#[0,0]⟩ ++ msg x
  let v := SHAKE256 u 64 ++ w1Encode d.high
  have lp : (pk x).size = 1312 := x.pk.size_toArray
  have lu : u.size = 98 := by
    unfold u
    rw [ByteArray.size_append,ByteArray.size_append,len,
      show (msg x).size = 32 from x.msg.size_toArray]; rfl
  have lv : v.size = 832 := by
    unfold v
    rw [ByteArray.size_append,len,digits_size d.high]
  let a := sponge w 16 0 10 x.pk.toArray
  let b := sponge a.1 17 10 1 (a.2.extract 0 64 ++ #[0,0] ++ x.msg.toArray)
  have tr : a.2.extract 0 64 = (SHAKE256 (pk x) 64).data :=
    bytes_hash w 16 0 10 64 (pk x) (by decide) (by decide) (by rw [lp]) (by rw [lp]; decide) (by decide)
  have mu : b.2.extract 0 64 = (SHAKE256 u 64).data := by
    have e := bytes_hash a.1 17 10 1 64 u (by decide) (by decide) (by rw [lu]) (by rw [lu]; decide) (by decide)
    have eu : u.data = a.2.extract 0 64 ++ #[0,0] ++ x.msg.toArray := by
      unfold u
      rw [ByteArray.data_append,ByteArray.data_append,tr]; rfl
    rw [eu] at e
    exact e
  have ec := bytes_hash b.1 18 11 7 32 v (by decide) (by decide) (by rw [lv]) (by rw [lv]; decide) (by decide)
  have ev : v.data = b.2.extract 0 64 ++ (w1Encode d.high).data := by
    unfold v
    rw [ByteArray.data_append,mu]
  rw [ev] at ec
  exact ec.trans (congrArg ByteArray.data h.hash.symm)

private theorem run_eq (m : Poly) (cells : Array IntPoly) (d : Decoded)
    (e : cells[39]! = SampleInBall d.challenge) :
    (do let seed ← seedLoop (d.z.map toRq) d.t1
        runBank m cells seed) =
      (List.range' 0 4).foldlM (solve m) (startBank d.z d.t1 (SampleInBall d.challenge),#[]) := by
  have length : ([:4] : Std.Legacy.Range).size = 4 := rfl
  simp only [seedLoop,runBank,Std.Legacy.Range.forIn_eq_forIn_range',length,
    List.forIn_pure_yield_eq_foldl,pure_bind,e]
  exact option_forIn _ _ _ (solve m) (solveLoop_eq m)

structure RecordValues (x : Signed) (ws : Words) (p : Position) (d : Decoded) : Prop where
  fips : Accepted x d
  z : p.z = d.z
  hints : p.hints = d.hints
  matrix : MatrixValues d.rho p.matrix p.candidates
  ball : BallValues d.challenge p.ball p.ranks p.cells
  bank : Filled d 4 (p.transforms,p.quotients)
  digits : p.digits = (w1Encode d.high).data
  words : ∃ w, matrixSamples (Array.replicate 43026 0) d.rho = some (w,p.matrix,p.candidates) ∧
    let b := sponge w 19 18 2 d.challenge.data
    p.ball = b.2 ∧ ws = (hashChain b.1 x p.digits).1 ∧
    (hashChain b.1 x p.digits).2.extract 0 32 = d.challenge.data

private theorem pass {p : Prop} [Decidable p] (h : p) : (guard p : Option Unit) = some () := by
  simp [guard,h]

private theorem finish_eq {x : Signed} {d : Decoded} (h : Accepted x d) (m c : Poly)
    (b : Words × Array UInt8) (r : Poly) (cells : Array IntPoly) (st : Work)
    (hf : Filled d 4 st) :
    finish x d m c b r cells st = some ((hashChain b.1 x (w1Encode d.high).data).1,
      ⟨d.z,d.hints,m,c,b.2,r,cells,st.1,st.2,(w1Encode d.high).data⟩) := by
  have check := hash_check h b.1
  unfold finish
  rw [high_eq hf]
  simp [guard,check]

theorem position_complete (x : Signed) (hv : valid x) (hc : capped x) :
    ∃ ws p d, position x = some (ws,p) ∧ RecordValues x ws p d := by
  obtain ⟨d,h⟩ := accepted x hv hc
  obtain ⟨⟨w,m,c⟩,mat,hm⟩ := matrix_done h (Array.replicate 43026 0)
  let b := sponge w 19 18 2 d.challenge.data
  obtain ⟨r,cells,ball,hb⟩ := ball_done h w
  obtain ⟨st,bank,hf⟩ := bank_done h (m:=m) (c:=c) hm
  let digits := (w1Encode d.high).data
  let p : Position := ⟨d.z,d.hints,m,c,b.2,r,cells,st.1,st.2,digits⟩
  refine ⟨(hashChain b.1 x digits).1,p,d,?_,h,rfl,rfl,hm,hb,hf,rfl,w,mat,rfl,rfl,hash_check h b.1⟩
  rw [position_eq]
  unfold positionModel
  refine Option.bind_eq_some_iff.mpr ⟨_,h.key,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,h.fields,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,pass h.norm,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,mat,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,ball,?_⟩
  obtain ⟨seed,init,run⟩ := Option.bind_eq_some_iff.mp ((run_eq m cells d hb.last).trans bank)
  refine Option.bind_eq_some_iff.mpr ⟨_,init,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,run,finish_eq h m c b r cells st hf⟩

end MldsaGkr.Prover.Values
