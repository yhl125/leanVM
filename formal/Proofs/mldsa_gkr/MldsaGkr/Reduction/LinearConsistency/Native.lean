import MldsaGkr.Reduction.LinearConsistency.Layout
import MldsaGkr.Reduction.RowConstraints.Polynomial

namespace MldsaGkr.Reduction.LinearConsistency
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Rows MldsaGkr.Reduction.RowConstraints

/-- The indices before subtracting SparseBall's eleven or HintDecode's thirty-two view columns. -/
inductive Primary where | zdF | xaV | xaOrd | scY | scN | sjS | sbCur | hdY | hdPy | heE
def Primary.spec : Primary → Table × String × ℕ × ℕ
  | .zdF => (.zd,"f",0,18) | .xaV => (.xa,"v",0,23) | .xaOrd => (.xa,"ord",23,9)
  | .scY => (.sc,"y",0,8) | .scN => (.sc,"n",8,6) | .sjS => (.sj,"s",8,1)
  | .sbCur => (.sb,"cur",11,2) | .hdY => (.hd,"y",32,8) | .hdPy => (.hd,"py",40,8)
  | .heE => (.he,"e",0,32)

def Primary.source (k : Primary) (r b : ℕ) := WireSource.bit (columnOffset k.spec.1 r (k.spec.2.2.1+b))

/-- Each match arm of wiring.rs::families, using the raw segment bases.
An omitted source tap is the zero bit. -/
def nativePair (f : Family) (r b : ℕ) : WireSource × WireSource :=
  match f with
  | .responseBits => (Primary.zdF.source r b, .bit (524288 + (256 + 18*r + b)))
  | .highBits => (.bit (1318912 + (6*r+b)), .portBit .rd r "digit" b)
  | .matrixCandidate =>
    let s := r / 512
    let u := r % 512
    let q := 24*(u%56)+b
    let a := if u/56 < 5 then iw (8*s+u/56+1) (q/64) else term s (q/64)
    (Primary.xaV.source r b, .bit (64*a + q%64))
  | .matrixCounter => (Primary.xaOrd.source r b, if r % 512 > 0 then .portBit .xa (r-1) "nxt" b else .zero)
  | .challengeByte =>
    let (a,byte) := if r < 128 then (iw 79 ((8+r)/8), (8+r)%8)
                    else (term 19 ((r-128)/8), (r-128)%8)
    (Primary.scY.source r b, .bit (64*a+(8*byte+b)))
  | .challengeCounter => (Primary.scN.source r b, if r > 0 then .portBit .sc (r-1) "nxt" b else .zero)
  | .signBit => (Primary.sjS.source r 0, .bit (64*iw 79 0+r))
  | .challengeRecurrence => (Primary.sbCur.source r b, if r ≥ 256 then .portBit .sb (r-256) "nxt" b else .zero)
  | .hintIndex =>
    if r < 128 then (Primary.hdY.source r b, .bit (524288 + (8*(2336+r)+b)))
    else (Primary.hdPy.source (r-128) b, if r-128 > 0 then Primary.hdY.source (r-128-1) b else .zero)
  | .hintEndpoint => (Primary.heE.source 0 (8*r+b), .bit (524288 + (8*(2416+r)+b)))
  | .messagePrefix => (.bit (1783296+r), if 16 ≤ r ∧ r < 272 then .bit (2396160+(r-16)) else .zero)

theorem nativePair_eq (f : Family) (r b : ℕ) : nativePair f r b = f.pins r b := by
  cases f <;> simp only [nativePair, Family.pins, Primary.source, Primary.spec, Nat.zero_add,
    Nat.sub_sub] <;> split_ifs <;> first | rfl | lia

end MldsaGkr.Reduction.LinearConsistency
