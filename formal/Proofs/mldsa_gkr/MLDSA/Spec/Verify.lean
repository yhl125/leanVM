module

public import MLDSA.Spec.Encoding
public import MLDSA.Spec.Rounding
public import MLDSA.Spec.Sampling

@[expose] public section

namespace MLDSA.Spec

def Params.zInRange (p : Params) (z : PolyVec p.l) : Bool :=
  vectorInfinityNorm z < p.γ₁-p.β

-- Keep the original matchers and single-step unfolding for existing proofs.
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

/-- FIPS 204 Algorithm 8, lines 1–13, plus §3.6.2's input length checks.
    Line 9 uses the equivalent coefficient-ring expression stated in FIPS. -/
def Params.verifyInternalCore (p : Params) (pk : PublicKey) (msg : Message) (sig : Signature) : Bool := Id.run do
  let some (ρ, t1) := p.pkDecode pk | return false                             -- line 1
  let some (ctilde, z, h) := p.sigDecode sig | return false                    -- lines 2–4
  let a := p.ExpandA ρ                                                         -- line 5
  let tr := SHAKE256 pk 64                                                     -- line 6
  let mu := SHAKE256Bits (BytesToBits tr ++ msg) 64                            -- line 7
  let c := toRq (p.SampleInBall ctilde)                                        -- line 8
  let zr := z.map toRq
  let az := p.matVec a zr
  let wApprox := az.zipWith (fun az_i t => rqSub az_i (rqMul c (scaleT1 t))) t1 -- line 9
  let w1 := h.zipWith (fun hi wi => hi.zipWith p.UseHint wi) wApprox           -- lines 10–11
  let ctilde' := SHAKE256 (mu ++ p.w1Encode w1) p.challengeBytes               -- line 12
  return p.zInRange zr && ctilde == ctilde'                                    -- line 13

-- Reuse the existing closed reduction at 44. Its generated matchers have
-- different arities from the generic ones, which matters for unfolding.
def Params.verifyInternal (p : Params) : PublicKey → Message → Signature → Bool :=
  match p with
  | p44 => MLDSA.Spec.verifyInternal
  | _ => p.verifyInternalCore

set_option smartUnfolding false in
theorem Params.verifyInternal_eq_core (p : Params) : p.verifyInternal = p.verifyInternalCore := by
  unfold Params.verifyInternal
  split
  · change MLDSA.Spec.verifyInternal = p44.verifyInternalCore
    unfold MLDSA.Spec.verifyInternal Params.verifyInternalCore
    rw [← sigDecode_eq_p44]
    rfl
  · rfl

/-- FIPS 204 Algorithm 3, lines 1–6. An overlong context (⊥) maps to false. -/
def verify (pk : PublicKey) (msg : Message) (ctx : Context) (sig : Signature) : Bool :=
  if ctx.size > 255 then false else
    let formatted := BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes ctx.size 1 ++ ctx) ++ msg
    verifyInternal pk formatted sig

/-- FIPS 204 Algorithm 3, lines 1–6. An overlong context (⊥) maps to false. -/
def Params.verify (p : Params) (pk : PublicKey) (msg : Message) (ctx : Context) (sig : Signature) : Bool :=
  if ctx.size > 255 then false else
    let formatted := BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes ctx.size 1 ++ ctx) ++ msg
    p.verifyInternal pk formatted sig

theorem verifyInternal_eq_p44 : verifyInternal = p44.verifyInternal := rfl
theorem verify_eq_p44 : verify = p44.verify := rfl

end MLDSA.Spec
