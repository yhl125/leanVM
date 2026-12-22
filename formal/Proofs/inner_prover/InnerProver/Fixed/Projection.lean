import InnerProver.Fixed.Phase
import LeanVM.Prover.Keccak.Reduction

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open LeanVM.Prover.KeccakGkr
open Polynomial Finset

variable {k width live : Nat}

abbrev Masks (k live : Nat) := Pack k → Position live → Nat × Nat × Nat

def mask (ts : List (Fin width)) (B : Predecessor k width) (v : Pack k) : Nat :=
  packBits (fun i => if h : i < 16 then taps ts B v ⟨i,h⟩ else false) 16

def masks (L : Fin live → Gate width) (B : Predecessor k width) : Cache (Masks k live) :=
  let tab := Vector.ofFn fun v => Vector.ofFn fun j =>
    let g := gateAt L j
    (mask g.z B v, mask g.x B v, mask g.y B v)
  ⟨fun v => (tab.get v).get⟩

theorem mask_bit (ts : List (Fin width)) (B : Predecessor k width) (v : Pack k) (i : Lane) :
    (mask ts B v).testBit i.val = taps ts B v i := by
  simp only [mask, testBit_packBits, i.isLt, decide_true, Bool.true_and, dite_true]

private theorem sameEmbedding (i : Nat) :
    embP (E := E) i = LeanVM.Protocol.KeccakGkr.embP i := by
  ext j
  rw [embP_coeff, LeanVM.Protocol.KeccakGkr.embP_coeff, Verifier.rmfe_tables_eq.1]
  rfl

private theorem embed_mask (ts : List (Fin width)) (B : Predecessor k width) (v : Pack k) :
    embed (E := E) (operand ts B v) =
      LeanVM.Protocol.KeccakGkr.polyOfBits
        (LeanVM.Protocol.KeccakGkr.bitsFrom (embedMask (mask ts B v)) 24) := by
  rw [← embSum_eq (mask ts B v).testBit _ (fun _ _ => rfl), ← Fin.sum_univ_eq_sum_range]
  unfold embed
  apply sum_congr rfl
  intro i _
  rw [mask_bit _ _ _ i, sameEmbedding]
  rfl

private theorem embed_ones :
    embed (E := E) (fun _ => 1) = LeanVM.Protocol.KeccakGkr.kP := by
  rw [LeanVM.Protocol.KeccakGkr.kP, ← Fin.sum_univ_eq_sum_range]
  simp only [embed, sameEmbedding]

def productMask (m : Nat × Nat × Nat) : Nat :=
  clmul 24 kappaBits (embedMask m.1) ^^^ clmul 24 (embedMask m.2.1) (embedMask m.2.2)

private theorem gate_coeff (g : Gate width) (B : Predecessor k width) (v : Pack k) (c : Nat) :
    (gatePoly (E := E) g B v).coeff c =
      bitE ((productMask (mask g.z B v, mask g.x B v, mask g.y B v)).testBit c) := by
  rw [gatePoly, embed_ones, kP_eq, embed_mask, embed_mask, embed_mask, coeff_add,
    coeff_mul_embed _ _ (embedMask_lt _), coeff_mul_embed _ _ (embedMask_lt _),
    productMask, Nat.testBit_xor, bitE_xor]
  rfl

/-- Carry-less products are formed once per pack and padded position. Only
the equality weight of the pack needs a field multiplication per coefficient. -/
def coefficients (m : Masks k live) (r : Fin k → E) (a : Fin live → E) : Cache (Fin 47 → E) :=
  let eq := Vector.ofFn (packEq r)
  let polys := Vector.ofFn fun v => Vector.ofFn fun j => productMask (m v j)
  ⟨fun c => ∑ v, eq.get v * ∑ j, if ((polys.get v).get j).testBit c.val then weightAt a j else 0⟩

theorem coefficients_eq (L : Fin live → Gate width) (B : Predecessor k width)
    (r : Fin k → E) (a : Fin live → E) (c : Fin 47) :
    (coefficients (masks L B).read r a).read c = (honest L B r a).coeff c := by
  simp only [coefficients, masks, Vector.get_ofFn, honest, finsetSum_coeff, coeff_C_mul, gate_coeff,
    bitE, mul_ite, mul_one, mul_zero, mul_sum]

/-- The coefficients sent represent the entire polynomial, including its constant. -/
theorem message_eq (L : Fin live → Gate width) (B : Predecessor k width)
    (r : Fin k → E) (a : Fin live → E) :
    message (coefficients (masks L B).read r a).read = honest L B r a := by
  ext j
  by_cases h : j < 47
  · exact (message_coeff _ ⟨j,h⟩).trans (coefficients_eq L B r a ⟨j,h⟩)
  · have lt : 46 < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((message_degree _).trans_lt lt),
        coeff_eq_zero_of_natDegree_lt ((honest_degree ..).trans_lt lt)]

theorem projection_eq (L : Fin live → Gate width) (B : Predecessor k width)
    (r : Fin k → E) (a : Fin live → E) (μ : Lane → E) :
    wireProjection μ (coefficients (masks L B).read r a).read = incoming L B r a μ := by
  rw [wire_projection_eq, message_eq, honest_projection]

theorem eval_coefficients (L : Fin live → Gate width) (B : Predecessor k width)
    (r : Fin k → E) (a : Fin live → E) (s : E) :
    polyEval (List.ofFn (coefficients (masks L B).read r a).read) s = (honest L B r a).eval s := by
  rw [← message_eq, LeanVM.Protocol.EndToEnd.Front.polyEval_eq_sum_range, List.length_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  simp only [message, eval_finsetSum, Polynomial.eval_mul, eval_C, eval_pow, eval_X, read_ofFn]

end MldsaGkr.Prover.Fixed
