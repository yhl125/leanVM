import MldsaGkr.Verifier.Program
import MldsaGkr.FixedTableSize
import MldsaGkr.Verifier.History

namespace MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Compile.Rom

def frontClaims (n p : Nat) (d : Digest) : VerifierProgram (List StackClaim) := do
  require (validSize n p)
  shapeFrag n p
  rootFrag p
  reducedClaims n p d

def innerProgram (n p : Nat) (d : Digest) : VerifierProgram Bool := do
  let cs ← frontClaims n p d
  openingFrag p cs
  return true

def innerProgramG (n p : Nat) (d : Digest) : VerifierProgram (Bool × Whir.Sound.WhirTrace) := do
  let cs ← frontClaims n p d
  let tr ← Whir.Sound.verifyStackedOpeningG (16+p) 1 cs
  return (true,tr)

theorem innerProgramG_eq (n p : Nat) (d : Digest) :
    (innerProgramG n p d).bind (fun r => ret r.1) = innerProgram n p d := by
  change ((frontClaims n p d).bind _).bind _ = (frontClaims n p d).bind _
  rw [VerifierProgram.bind_assoc]
  congr 1
  funext cs
  change ((Whir.Sound.verifyStackedOpeningG (16+p) 1 cs).bind _).bind _ =
    (verifyStackedOpening (16+p) 1 cs).bind _
  rw [← Whir.Sound.verifyStackedOpeningG_unit]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]

def guardedFamily (P : Digest → VerifierProgram Bool) : VerifierProgram Bool :=
  readWords 4 fun ls => P (digestOfLanes ls)

theorem after_digestRoot (P : Digest → VerifierProgram Bool) (d : Digest) :
    (guardedFamily P).after (innerRoot d) = some (P d) := by
  unfold guardedFamily innerRoot
  rw [← List.append_nil ((d.toList.map K.ofLane).map wordE |>.map Ev.read),
    after_readWords' _ _ (by simp)]
  have hd : digestOfLanes (d.toList.map K.ofLane) = d := by
    apply Vector.ext
    intro i hi
    simp [digestOfLanes,List.getD_eq_getElem?_getD]
  simp [hd,VerifierProgram.after]

def innerAnyProgram (n p : Nat) : VerifierProgram Bool :=
  readWords 4 fun ls => innerProgram n p (digestOfLanes ls)

theorem after_innerRoot (n p : Nat) (d : Digest) :
    (innerAnyProgram n p).after (innerRoot d) = some (innerProgram n p d) := after_digestRoot _ _

theorem nodeAt_innerRoot (n p : Nat) (d : Digest) :
    nodeAt (innerAnyProgram n p) (innerRoot d) = innerProgram n p d := by simp [nodeAt,after_innerRoot]

theorem commits_innerRoot (d : Digest) : commits (innerRoot d) = [] := commits_map_read _

theorem innerRoot_eq_of_prefix {d d' : Digest} {h : List Ev} (a : innerRoot d <+: h)
    (b : innerRoot d' <+: h) : d = d' := by
  have len (x : Digest) : (innerRoot x).length = 4 := by simp [innerRoot]
  have he : innerRoot d = innerRoot d' := by
    rcases List.prefix_or_prefix_of_prefix a b with hp | hp
    · exact hp.eq_of_length (by rw [len,len])
    · exact (hp.eq_of_length (by rw [len,len])).symm
  have hs := List.map_injective_iff.mpr (fun a b h => Ev.read.inj h) he
  have hk := List.map_injective_iff.mpr wordE_injective hs
  have ofLaneInj : Function.Injective K.ofLane := fun a b h => congrArg K.lane h
  exact Vector.toList_inj.mp (List.map_injective_iff.mpr ofLaneInj hk)

def innerGoodRun (n : Count) (p : Nat) (d : Digest) (h : List Ev) : Prop :=
  ∀ tr, (innerProgramG n.val p d).after h = some (.ret (true,tr)) →
    Whir.Sound.traceGood (fixedCodes p) 0 (Whir.Sound.lvl0Pred (16+p) (badQ (p := p) n d h)) tr (commits h)

end MldsaGkr.Verifier
