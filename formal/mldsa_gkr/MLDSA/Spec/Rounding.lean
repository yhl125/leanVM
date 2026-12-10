module

public import MLDSA.Spec.Ring

@[expose] public section

namespace MLDSA.Spec

/-- FIPS 204 Algorithm 36, lines 1–8, including the q - 1 corner case. -/
def Decompose (r : Zq) : Int × Int :=
  let rp : Int := r.val
  let r0 := centeredMod rp (2*γ₂)
  if rp-r0 = q - 1 then (0, r0-1)
  else ((rp-r0)/(2*γ₂), r0)

/-- FIPS 204 Algorithm 40, lines 1–5; subtraction is integer subtraction. -/
def UseHint (h : Bool) (r : Zq) : Int :=
  let (r1, r0) := Decompose r
  if h then
    if r0 > 0 then (r1+1) % (m : Int) else (r1-1) % (m : Int)
  else r1

end MLDSA.Spec
