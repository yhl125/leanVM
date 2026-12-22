import InnerProver.Rows.All
import InnerProver.Lanes.All
import InnerProver.Families.All
import InnerProver.Linear.All
import InnerProver.Rings.All

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)
open Proof.Protocol Root

set_option linter.unusedVariables false in
def monitored (n : Nat) (D : D32) (g : WordStack n) : Script (List (List E)) := do
  let p := depth n
  let (z, os) ← (do
    let (z, β, leaves) ← rootScript n g
    let os ← rowcheckScript p g β leaves
    return (z, os))
  let k ← lanesScript n g
  let (vs, points) ← familiesScript p (depth_ge n) g
  let (r,s) ← lincheckScript n p g os k vs
  (ringsScript p r s k.point k.slices z).bind (openingScatter p (stackColumn p g).values.toArray)
  return points

def body (n : Nat) (D : D32) (g : WordStack n) : Script Bool := do
  let points ← monitored n D g
  return points.any zeroDenominator

-- Reassociate the reader at the two fragment boundaries that group multiple phases.
private theorem grouped (n : Nat) (D : D32) :
    program n D = (do
      let p := depth n
      let (c,os) ← (do
        let (c,β,leaves) ← rootProgram n
        let os ← Verifier.rowcheckFrag p β leaves
        return (c,os))
      let k ← Verifier.keccakFrag p
      let vs ← familyInputs p families
      let (r,s) ← Verifier.lincheckFrag n p (Verifier.pinDigest D) os k vs
      let a ← Verifier.ringAFrag r s
      let b ← Verifier.ringBFrag k.point k.slices
      plainOpening (generated p) (Verifier.stackClaims p a b c)
      return true) := by
  rw [program_split]
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.pure_eq,
    VerifierProgram.ret_bind, families_bind]

attribute [local irreducible] Follows
set_option maxRecDepth 8192

private theorem withPoints (pts : List (List E)) (ls : List Nat) (h : pts.map List.length = ls)
    {S : Script Unit} {P : VerifierProgram Bool} {cs : Commits}
    (hf : Follows (fun _ _ v => v = true) S P cs) :
    Follows (fun _ xs v => v = true ∧ xs.map List.length = ls)
      (S.bind fun _ => .ret pts) P cs := by
  rw [← VerifierProgram.bind_ret P]
  exact Follows.bind_of hf fun _ _ _ hv => Follows.ret_ret ⟨hv,h⟩

private theorem monitored_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    let p := depth n
    Follows (fun _ points verdict => verdict = true ∧ points.map List.length =
      List.replicate 8 (p+9) ++ List.replicate 8 (p+8) ++
      List.replicate 8 (p+6) ++ List.replicate 13 (p+6))
      (monitored n D (canonical n g)) (program n D) [] := by
  have hp := (depth_le_iff n 24).mpr ⟨by decide, hi⟩
  have good := canonical_good n D g hg
  obtain ⟨bf,pw,_⟩ := good_views n D _ good
  rw [grouped]
  unfold monitored
  refine Follows.bind_of (root_rows_complete n lo hi D g hg) ?_
  rintro cs ⟨z,os⟩ ⟨c,os'⟩ ⟨hcs,hz,he,ho⟩
  dsimp only at hz he ho
  subst os' cs
  refine Follows.bind_of (lanes_complete n D _ good _) ?_
  rintro _ k _ ⟨rfl,rfl,hi',hl,hw,hs⟩
  refine Follows.bind_of (families_complete _ (depth_ge n) hp _ bf pw _) ?_
  rintro _ ⟨vs,pts⟩ vs' ⟨rfl,he,hb,shape,_⟩
  dsimp only at he shape
  subst vs'
  refine Follows.bind_of (lincheck_good n D _ good os k vs ho hi' hl hw hs hb _) ?_
  rintro _ ⟨r,s⟩ _ ⟨rfl,rfl,_,_,ha,_⟩
  have hq := funext (stackColumn_qk n (canonical n g))
  rw [← hq] at hs
  have tail := rings_opening_complete _ (depth_ge n) hp _ (root_shaped n g) r s k.point k.slices
    ha hs z c hz
  apply withPoints pts _ shape tail

theorem monitor_shape (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    let p := depth n
    Follows (fun _ points _ => points.map List.length =
      List.replicate 8 (p+9) ++ List.replicate 8 (p+8) ++
      List.replicate 8 (p+6) ++ List.replicate 13 (p+6))
      (monitored n D (canonical n g)) (program n D) [] :=
  Follows.mono (fun _ _ _ h => h.2) _ _ _ (monitored_complete n lo hi D g hg)

theorem follows_body (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    Follows (fun _ _ verdict => verdict = true)
      (body n D (canonical n g)) (program n D) [] := by
  rw [← VerifierProgram.bind_ret (program n D)]
  exact Follows.bind_of (monitored_complete n lo hi D g hg) fun _ _ _ h => Follows.ret_ret h.1

end MldsaGkr.Prover
