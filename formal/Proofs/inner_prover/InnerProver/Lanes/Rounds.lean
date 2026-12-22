import LeanVM.Prover.Keccak.Reduction

namespace MldsaGkr.Prover.Lanes
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Prover LeanVM.Prover.KeccakGkr

/-- At zero, recover the linear term from h(1). The table fold always runs,
so the next coordinate can also be zero. -/
def round (κ : E) (w : Array E) (st : PackState) : List E :=
  let h := packRound κ w st
  if st.rest.head? == some 0 then
    let a := h.getD 0 0
    let c := h.getD 2 0
    [a, a + c + polyEval h 1, c]
  else h

theorem round_eq (κ : E) (w : Array E) : round κ w = packRound κ w := by
  funext st
  unfold round
  dsimp only
  split
  · have hl := length_packRound κ w st
    generalize packRound κ w st = h at hl ⊢
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    simp only [List.getD_eq_getElem?_getD, polyEval, List.foldr_cons, List.foldr_nil,
      mul_one, zero_add]
    change [a, a + c + (c + b + a), c] = [a,b,c]
    have e : a + c + (c + b + a) = a + a + (c + c) + b := by ac_rfl
    rw [e, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
  · rfl

-- Spec/Prover/KeccakLayer.layerProve and layersProve, replacing only packRound.
private def layer (col : Nat → K) (P d : Nat) (claim : KeccakClaim) : Script KeccakClaim :=
  let masks := layerMasks col P (11 - d)
  (Script.sendList (gCoeffs P masks claim.point claim.weights)).bind fun _ ↦
  Script.sampleE.bind fun t ↦
  let s := keccakLayerPoint t
  let mu := keccakInstanceWeights s
  let κ := sumE mu
  let w := claim.weights.toArray
  (sumcheckBy (round κ w) packFold (claim.point.map some)
      (packStart masks mu claim.point)).bind fun pk ↦
  (sumcheckBy (posRound κ) posFold (List.replicate keccakLocalBits none)
      (posStart (pk.2.get 0) w)).bind fun ps ↦
  let t0 := ps.2.t0.getD 0 0
  let t1 := ps.2.t1.getD 0 0
  let t2 := ps.2.t2.getD 0 0
  (Script.sendList [t0, t1, t2]).bind fun _ ↦
  Script.sampleE.bind fun b ↦
  Script.ret ⟨t0 + b * (t1 + b * t2), mu, pk.1, keccakLinearTranspose (batchWeights ps.1 b)⟩

/-- The honest layers `ds`. -/
private def layers (col : Nat → K) (P : Nat) : List Nat → KeccakClaim → Script KeccakClaim
  | [], claim => .ret claim
  | d :: ds, claim => (layer col P d claim).bind fun c ↦ layers col P ds c

private theorem layers_eq (col : Nat → K) (P : Nat) (ds : List Nat) :
    layers col P ds = layersProve col P ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    funext claim
    simp only [layers, layersProve, layer, layerProve, round_eq, ih]

-- Spec/Prover/Keccak.keccakProve with the same change in each of the twelve layers.
def reduce (col : Nat → K) (P : Nat) (inst : List E) (output inputs : List E × E) :
    Script Unit :=
  (Script.sampleN keccakSegmentBits).bind fun segment ↦
  let committedW :=
    slotWeightOf (eqKernel segment) output.1.toArray 1 (keccakSegments - 1)
  let iw := inputSlotWeights inputs.1
  let blockW (o z : Nat) : E := (iw.getD o #[]).getD z 0
  let eq := eqTable inst
  let committedSums := stepSums col (P + 4) committedW
  let committed := sumRange (2 ^ (P + 4)) fun x ↦ eq.getD x 0 * committedSums.getD x 0
  (Script.sendE committed).bind fun _ ↦
  let first := keccakFirstClaim inst segment output committed
  (layers col P (List.range' 0 12) first).bind fun claim ↦
  Script.sampleE.bind fun gamma ↦
  openProve col P claim eq committedSums committedW blockW gamma

theorem reduce_eq (col : Nat → K) (P : Nat) (inst : List E) (output inputs : List E × E) :
    reduce col P inst output inputs = keccakProve col P inst output inputs := by
  simp only [reduce, keccakProve, layers_eq]

end MldsaGkr.Prover.Lanes
