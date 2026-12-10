import MldsaGkr.Proof.Protocol.GadgetInitial
import MldsaGkr.Proof.Protocol.LayerChain

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound
noncomputable section
set_option maxRecDepth 8192

private def drawTable {h : Nat} (f : TerminalDraw.Family)
    (a : TerminalDraw.Table E (4+High h (memberBits f)) (Nat.clog 2 f.live))
    (cap : 4+h ≤ 53) (carry : Prop) :
    let k := 4+High h (memberBits f)
    Spec (sampleChallenges (k+Nat.clog 2 f.live))
      (fun _ => carry ∨ ∃ b j, a b j ≠ prescribed f.live b j)
      (fun xs _ => xs.length = k+Nat.clog 2 f.live ∧ (carry ∨
        let pt := fun i : Fin (k+Nat.clog 2 f.live) => xs.getD i 0
        MvPolynomial.eval pt (mle a) ≠ publicValue (k := k) (t := Nat.clog 2 f.live) f.live pt))
      εmsg (rawError (k+Nat.clog 2 f.live)) 0 := by
  cases f with
  | eightButterflies => exact gadgetStartSpecAll .eightButterflies cap carry a
  | fourButterflies => exact gadgetStartSpecAll .fourButterflies cap carry a
  | oneButterfly => exact gadgetStartSpecAll .oneButterfly cap carry a
  | pw => exact gadgetStartSpecAll .pw cap carry a

def familyCore {h : Nat} (f : TerminalDraw.Family) : VerifierProgram GadgetClaim := do
  let k := 4+High h (memberBits f)
  let total := k+Nat.clog 2 f.live
  grindProofOfWork (grindingBits total)
  let xs ← sampleChallenges total
  let c := nativeInitial k f.live xs
  let y ← readScalar
  require (y = c.value)
  (layerCode (net f)).foldlM (layerStep (4+h)) c

def familyCoreSpecAll {h : Nat} (f : TerminalDraw.Family) (hp : 4+h ≤ 53)
    (g : MldsaGkr.Bridge.Records.Stack (2^(4+h))) (carry : Prop) :
    let B := inputs g f
    let a := table (E := E) ((net f).eval B)
    Spec (familyCore (h := h) f)
      (fun _ => carry ∨ ∃ b j, a b j ≠ prescribed f.live b j)
      (fun out _ => ∃ next : Claim E (High h (memberBits f)) (inputWidth f), out = wireClaim next ∧
        (carry ∨ next.value ≠ next.trueValue B)) εmsg 0 0 := by
  let B := inputs g f
  let a := table (E := E) ((net f).eval B)
  let k := 4+High h (memberBits f)
  let bits := k + Nat.clog 2 f.live
  let P := carry ∨ ∃ b j, a b j ≠ prescribed f.live b j
  have grind : grindingBits bits ≠ 0 := by
    apply positive_work
    dsimp only [bits,k,High]
    lia
  have bound : discounted bits (grindingBits bits) ≤ εmsg := grindingBits_discount _
  unfold familyCore
  apply (Spec.grindPos (Post := fun _ _ => P) grind (fun _ hp => hp) bound).bind'
  intro _
  apply (drawTable f a (by lia) carry).bind'
  intro xs
  by_cases len : xs.length = bits
  · let r := fun i : Fin bits => xs.getD i.val 0
    let init := initial r (publicValue (k := k) (t := Nat.clog 2 f.live) f.live r)
    have input : nativeInitial k f.live xs = wireClaim init := by
      have e : List.ofFn r = xs := ofFn_getD len
      exact (congrArg (nativeInitial k f.live) e.symm).trans (native_initial r)
    let W := carry ∨ init.value ≠ init.trueValue ((net f).eval B)
    apply (Spec.readE (Post := fun _ _ => W) (T := 0) (fun _ _ h0 =>
      h0.2.imp_right (fun ne eq => ne ((initial_eval ((net f).eval B) r init.value).trans eq.symm))) zero_le).bind'
    intro y
    rw [input]
    apply (Spec.require (Post := fun _ _ => W) (fun _ hw _ => hw)).bind'
    intro _
    exact layerChainSpec (by lia) (net f) B init carry
  · exact Spec.dead.mono (fun _ h => len h.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end
end MldsaGkr.Proof.Protocol
