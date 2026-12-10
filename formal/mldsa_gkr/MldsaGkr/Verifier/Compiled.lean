import MldsaGkr.Verifier.Program
import LeanVM.Prover.Fast.Verifier
import LeanVM.Protocol.Verifier.KeccakPack

fast_copy_modules_final LeanVM.Protocol.Verifier.KeccakPack MldsaGkr.Verifier.Front MldsaGkr.Verifier.Rows MldsaGkr.Verifier.Gadget
run_elab do
  let env ← Lean.getEnv
  for user in [`MldsaGkr.Verifier.kernelArray, `MldsaGkr.Verifier.getE, `MldsaGkr.Verifier.formAt,
      `MldsaGkr.Verifier.flatTerm, `MldsaGkr.Verifier.boundaryTerm, `MldsaGkr.Verifier.block,
      `MldsaGkr.Verifier.output, `MldsaGkr.Verifier.linearAt] do
    let declarations := env.constants.map₁.toList.filterMap fun (name, _) =>
      if Lean.privateToUserName? name == some user then some name else none
    let [name] := declarations | throwError "expected one private declaration for {user}"
    unless ← LeanVM.Prover.Fast.copyDecl name true do throwError "could not copy {name}"

fast_copy_modules_final MldsaGkr.Verifier.Linear MldsaGkr.Verifier.Program
