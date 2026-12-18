import MldsaGkr.Verifier.Program
import LeanVM.Prover.Fast.Verifier
import LeanVM.Protocol.Verifier.KeccakPack

fast_copy_modules_complete LeanVM.Protocol.Verifier.KeccakPack
  MldsaGkr.Verifier.Front MldsaGkr.Verifier.Rows MldsaGkr.Verifier.Gadget
  MldsaGkr.Verifier.Linear MldsaGkr.Verifier.Program
