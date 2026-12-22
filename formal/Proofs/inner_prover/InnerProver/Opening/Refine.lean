import InnerProver.Opening.Script
import LeanVM.Protocol.Whir.Complete.Opening
import LeanVM.Prover.Assemble

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanVM.Prover.Enc

/-- The list specification, using the generated levels even above stack log 30. -/
def openingSpec (p : Nat) (q : Column (16+p)) (claims : List StackClaim) : Script Unit := do
  let c ← Script.sampleE
  levelsA (16+p) (config (generated p))
    (basisTable (16+p) (powers c claims.length) claims).toArray (stackTable (16+p) q).toArray

private theorem openTables_eq (p : Nat) (q : Column (16+p)) (claims : List StackClaim)
    (basis : List E → Array E)
    (h : ∀ s, (basis s).toList = basisTable (16+p) s claims) :
    Opening.openTables p q.values.toArray claims.length basis = openingSpec p q claims := by
  have hw (s) : basis s = (basisTable (16+p) s claims).toArray := by
    rw [← h, Array.toArray_toList]
  simp only [Opening.openTables, openingSpec, hw, ← toList_stackTableA q, Array.toArray_toList]

/-- Direct tabulation works for every claim function, including at zero challenges. -/
theorem openingScript_eq (p : Nat) (q : Column (16+p)) (claims : List StackClaim) :
    openingScript p q.values.toArray claims = openingSpec p q claims := by
  apply openTables_eq
  intro s
  refine list_ext_getD (by simp [openingBasis, basisTable]) fun i hi => ?_
  have hi' : i < 2 ^ (16+p) := by simpa [openingBasis] using hi
  rw [toList_getD_E, openingBasis, Array.getD_ofFn _ hi', basisTable, getD_tableOf _ _ _ hi']
  rfl

/-- Scatter uses the same weights as the descriptions' denotations. -/
theorem openingScatter_eq (p : Nat) (q : Column (16+p)) (claims : List ClaimDesc) :
    openingScatter p q.values.toArray claims = openingSpec p q (claims.map ClaimDesc.denote) := by
  unfold openingScatter
  simpa only [List.length_map] using openTables_eq p q (claims.map ClaimDesc.denote)
    (fun s => basisTableA (16+p) s claims) (fun s => toList_basisTableA _ s claims)

/-- A ring placement may use a selector above its block. To run the scatter
against the verifier's claims it suffices to identify weights at stack length.
Neither script reads the target values. -/
theorem openingScatter_eq_on (p : Nat) (q : Column (16+p)) (ds : List ClaimDesc)
    (claims : List StackClaim)
    (h : ∀ x : List E, x.length = 16+p →
      ds.map (fun d => d.denote.1 x) = claims.map (fun c => c.1 x)) :
    openingScatter p q.values.toArray ds = openingScript p q.values.toArray claims := by
  rw [openingScatter_eq, openingScript_eq]
  have hn : ds.length = claims.length := by
    simpa only [List.length_map] using
      congrArg List.length (h (List.replicate (16+p) 0) (by simp))
  have hb (s) : basisTable (16+p) s (ds.map ClaimDesc.denote) = basisTable (16+p) s claims := by
    unfold basisTable tableOf
    refine List.map_congr_left fun i _ => ?_
    simp only [batchedBasis, List.map_map, Function.comp_def]
    rw [h _ (by simp only [List.length_append, List.length_take, List.length_drop,
      length_boolPoint]; omega)]
  simp only [openingSpec, List.length_map, hn, hb]

end MldsaGkr.Prover
