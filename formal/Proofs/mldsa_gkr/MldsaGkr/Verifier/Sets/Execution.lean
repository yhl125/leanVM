import MldsaGkr.Verifier.Sets.MoveRules
import MldsaGkr.Verifier.Sets.FixedTableSize
import MldsaGkr.Verifier.Execution

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

def frontClaims (v : Variant) (n p : Nat) (d : Digest) : VerifierProgram (List StackClaim) := do
  require (validSize n p)
  shapeFrag n p
  rootFrag v p
  reducedClaims v n p d

def innerProgram (v : Variant) (n p : Nat) (d : Digest) : VerifierProgram Bool := do
  let cs ← frontClaims v n p d
  openingFrag p cs
  return true

def innerProgramG (v : Variant) (n p : Nat) (d : Digest) : VerifierProgram (Bool × Whir.Sound.WhirTrace) := do
  let cs ← frontClaims v n p d
  let tr ← Whir.Sound.verifyStackedOpeningG (17+p) 1 cs
  return (true,tr)

theorem innerProgramG_eq (v : Variant) (n p : Nat) (d : Digest) :
    (innerProgramG v n p d).bind (fun r => ret r.1) = innerProgram v n p d := by
  change ((frontClaims v n p d).bind _).bind _ = (frontClaims v n p d).bind _
  rw [VerifierProgram.bind_assoc]
  congr 1
  funext cs
  change ((Whir.Sound.verifyStackedOpeningG (17+p) 1 cs).bind _).bind _ =
    (verifyStackedOpening (17+p) 1 cs).bind _
  rw [← Whir.Sound.verifyStackedOpeningG_unit]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]

theorem fixed_reject (v : Variant) {n p : Nat} (bad : ¬validSize n p = true) (d : Digest) :
    innerProgram v n p d = .fail := by
  rw [innerProgram,frontClaims,require,ite_eq_right bad]
  rfl

theorem wrong_depth (v : Variant) {n p : Nat} (wrong : p ≠ depth n) (d : Digest) :
    innerProgram v n p d = .fail :=
  fixed_reject v (fun ok => wrong ((validSize_iff ..).mp ok).2) d

def openingG {p : Nat} (s : Schedule p) (cs : List StackClaim) : VerifierProgram Whir.Sound.WhirTrace := do
  require (StackedOk cs)
  let scales := powers (← sampleChallenge) cs.length
  Whir.Sound.whirLevelsG (17+p) (((config s).head?.map (·.fold)).getD 0)
    (fun x => dot scales (cs.map fun c => c.1 x)) 0 (config s)
    ⟨dot scales (cs.map (·.2)),[],[]⟩

def programG (v : Variant) (n : Nat) (d : Digest) :=
  dispatch v n fun s => do
    let cs ← front v n s d
    let tr ← openingG s cs
    return (true,tr)

theorem programG_eq (v : Variant) (n : Nat) (d : Digest) :
    (programG v n d).bind (fun r => ret r.1) = program v n d := by
  unfold programG program dispatch
  cases preflight v n with
  | none => rfl
  | some s =>
    change ((front v n s d).bind _).bind _ = (front v n s d).bind _
    rw [VerifierProgram.bind_assoc]
    congr 1
    funext cs
    have erase : (openingG s cs).bind (fun _ => ret ()) = Profiles.openingFor 17 s cs := by
      delta openingG Profiles.openingFor
      simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,Whir.Sound.whirLevelsG_unit]
    rw [← erase]
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]

theorem fixed_table_trace (v : Variant) {n p : Nat} (ok : validSize n p = true) (d : Digest) :
    programG v n d = innerProgramG v n p d := by
  obtain ⟨valid,rfl,lo,hi⟩ := fixed_domain v ok
  have cfg := (Profiles.stock v lo (by omega)).1
  rw [ite_eq_left (show depth n ≤ 13 by omega)] at cfg
  let s := Profiles.schedule v (depth n)
  have hr : Profiles.rootFor 17 (layout v).words s = rootFrag v (depth n) := by
    delta rootFrag commitStack
    rw [cfg]
    obtain ⟨lv,rest,hc,hk,_⟩ := Profiles.root_geometry v lo (by omega)
    dsimp only [s]
    delta Profiles.rootFor
    rw [hc]
    change readCommitment (levelHeight (17+depth n) lv) (2^lv.fold)
        (Profiles.rowWords 17 (layout v).words lv.fold) =
      readCommitment (levelHeight (17+depth n) lv) (2^lv.fold) (layout v).live
    rw [hk]
    cases v <;> rfl
  have hf : front v n s d = frontClaims v n (depth n) d := by
    simp only [front,frontClaims,hr,ok,require,ite_true,VerifierProgram.bind_eq,VerifierProgram.ret_bind]
  have ho (cs) : openingG s cs = Whir.Sound.verifyStackedOpeningG (17+depth n) 1 cs := by
    delta openingG Whir.Sound.verifyStackedOpeningG Whir.Sound.verifyWhirG
    rw [cfg]
    rfl
  rw [programG,dispatch,preflight_eq v valid]
  change ((front v n s d).bind _) = _
  dsimp only [s] at ho
  simp only [hf,ho,innerProgramG,VerifierProgram.bind_eq]

theorem fixed_table_program (v : Variant) {n p : Nat} (ok : validSize n p = true) (d : Digest) :
    program v n d = innerProgram v n p d := by
  rw [← programG_eq, fixed_table_trace v ok, innerProgramG_eq]

theorem fixedFit {v : Variant} {n p : Nat} {s : Schedule (depth n)} (ok : validSize n p = true)
    (sel : preflight v n = some s) (d : Digest) :
    Fits (fun _ => True) (programOps v s) (innerProgram v n p d) :=
  fixed_table_program v ok d ▸ programFit sel d

theorem inner_rows (v : Variant) (n p : Nat) (d : Digest) :
    Rows (fun _ => True) (innerProgram v n p d) := by
  by_cases ok : validSize n p = true
  · rw [← fixed_table_program v ok]
    exact program_rows v n d
  · rw [fixed_reject v ok]
    trivial

end MldsaGkr.Verifier.Sets
