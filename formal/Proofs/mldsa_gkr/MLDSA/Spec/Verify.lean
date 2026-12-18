module

public import MLDSA.Spec.Encoding
public import MLDSA.Spec.Rounding
public import MLDSA.Spec.Sampling

@[expose] public section

namespace MLDSA.Spec

/-- FIPS 204 Algorithm 8, lines 1–13, plus §3.6.2's input length checks.
    Line 9 uses the equivalent coefficient-ring expression stated in FIPS. -/
def verifyInternal (pk : PublicKey) (msg : Message) (sig : Signature) : Bool := Id.run do
  let some (ρ, t1) := pkDecode pk | return false                         -- line 1
  let some (ctilde, z, h) := sigDecode sig | return false                -- lines 2–4
  let a := ExpandA ρ                                                    -- line 5
  let tr := SHAKE256 pk 64                                              -- line 6
  let mu := SHAKE256Bits (BytesToBits tr ++ msg) 64                      -- line 7
  let c := toRq (SampleInBall ctilde)                                    -- line 8
  let zr := z.map toRq
  let az := matVec a zr
  let wApprox := az.zipWith (fun az_i t => rqSub az_i (rqMul c (scaleT1 t))) t1 -- line 9
  let w1 := h.zipWith (fun hi wi => hi.zipWith UseHint wi) wApprox        -- lines 10–11
  let ctilde' := SHAKE256 (mu ++ w1Encode w1) (lambda/4)                 -- line 12
  return vectorInfinityNorm zr < γ₁-β && ctilde == ctilde'               -- line 13

/-- FIPS 204 Algorithm 3, lines 1–6. An overlong context (⊥) maps to false. -/
def verify (pk : PublicKey) (msg : Message) (ctx : Context) (sig : Signature) : Bool :=
  if ctx.size > 255 then false else
    let formatted := BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes ctx.size 1 ++ ctx) ++ msg
    verifyInternal pk formatted sig

end MLDSA.Spec
