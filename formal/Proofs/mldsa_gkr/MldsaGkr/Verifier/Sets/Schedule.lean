import MldsaGkr.Verifier.Sets.ShapeFront
import MldsaGkr.Verifier.Schedule
import MldsaGkr.Profiles.Transcript

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout prefixOpsFor openingSteps)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

def oodOps (p : Nat) := draws (17+p) ++ [.read]

theorem oodFit (p : Nat) : Fits (fun _ => True) (oodOps p) (oodFrag p) := by
  delta oodOps oodFrag readOod
  exact (Fits.draws _).seq fun _ _ => Fits.scalar.lastSeq fun _ _ => Fits.pure _ trivial

def reduceOps (v : Variant) (p : Nat) :=
  oodOps p ++ productPlan v p ++ rowOps v p ++ keccakOps v p ++
  familyOps v p .sixteen ++ familyOps v p .eight ++ familyOps v p .single ++
  familyOps v p .pointwise ++ linearOps v p ++ ringOps ++ ringOps

theorem reductionsFit (v : Variant) (n p : Nat) (hp : 4 ≤ p) (d : Digest) :
    Fits (fun _ => True) (reduceOps v p) (reducedClaims v n p d) := by
  unfold reduceOps reducedClaims
  simp only [List.append_assoc]
  refine (oodFit _).seq fun _ _ => (productFit v _).seq ?_
  rintro ⟨β,leaves⟩ _
  refine (rowFit v p β leaves).seq fun _ _ => (keccakFit v p).seq fun _ _ =>
    (gadgetFit v p hp .sixteen).seq fun _ _ => (gadgetFit v p hp .eight).seq fun _ _ =>
    (gadgetFit v p hp .single).seq fun _ _ => (gadgetFit v p hp .pointwise).seq fun _ _ =>
    (linearFit v n p _ _ _ _).seq ?_
  rintro ⟨r,s⟩ _
  exact (ringFit r s).seq fun _ _ => (ringFit _ _).lastSeq fun _ _ => Fits.pure _ trivial

def exchangeOps (v : Variant) (p : Nat) :=
  draws (17+p) ++ (Profiles.exchanges v p).flatMap Profiles.Exchange.ops ++ (reads 64 ++ draws 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem transcript_eq (v : Variant) {p : Nat} (hp : DepthOK v p) :
    reduceOps v p = exchangeOps v p := by
  obtain ⟨lo,hi⟩ := hp
  cases v
  · change p ≤ 23 at hi
    interval_cases p <;> decide +kernel
  · change p ≤ 22 at hi
    interval_cases p <;> decide +kernel

theorem prefix_eq (v : Variant) {p : Nat} (hp : DepthOK v p) :
    reads 4 ++ [.commit (p+12) 64] ++ reduceOps v p = prefixOpsFor v p := by
  rw [transcript_eq v hp]
  delta prefixOpsFor Profiles.headOps exchangeOps
  simp only [List.append_assoc]

theorem shapeFit (n p : Nat) : Fits (fun _ => True) (reads 4) (shapeFrag n p) := by
  delta shapeFrag
  exact (Fits.reads _).lastSeq fun _ _ => (Fits.check _).weakening (fun _ _ => trivial)

def programOps (v : Variant) {p : Nat} (s : Schedule p) := prefixOpsFor v p ++ openingSteps s

theorem root_shape {v : Variant} {n : Nat} {s : Schedule (depth n)}
    (ok : preflight v n = some s) :
    Profiles.rootFor 17 (layout v).words s = readCommitment (depth n+12) 64 (layout v).live := by
  obtain ⟨hp,cap,_,rfl⟩ := preflight_checked ok
  exact Profiles.root_shape v hp.1 (by omega)

theorem frontFit {v : Variant} {n : Nat} {s : Schedule (depth n)}
    (ok : preflight v n = some s) (d : Digest) :
    Fits (fun _ => True) (prefixOpsFor v (depth n)) (front v n s d) := by
  have hp := (preflight_checked ok).1
  rw [← prefix_eq v hp,List.append_assoc,front,root_shape ok]
  exact (shapeFit _ _).seq fun _ _ => (commitFit _ _).seq fun _ _ => reductionsFit v n _ hp.1 d

theorem programFit {v : Variant} {n : Nat} {s : Schedule (depth n)}
    (ok : preflight v n = some s) (d : Digest) :
    Fits (fun _ => True) (programOps v s) (program v n d) := by
  rw [program,dispatch,ok]
  obtain ⟨hp,cap,_,rfl⟩ := preflight_checked ok
  exact (frontFit ok d).seq fun cs _ =>
    (Profiles.commitment_rows v hp.1 (by omega) cs).2.2.2.lastSeq fun _ _ => Fits.pure _ trivial

theorem success_ops {v : Variant} {n : Nat} {s : Schedule (depth n)} {d : Digest} {h : List Ev}
    (ok : preflight v n = some s) (run : (program v n d).after h = some (.ret true)) :
    h.map EvOp = programOps v s := by
  obtain ⟨t,eq,fit⟩ := (programFit ok d).history run
  cases fit
  exact (List.append_nil _).symm.trans eq

end MldsaGkr.Verifier.Sets
