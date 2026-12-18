import MldsaGkr.Proof.Protocol.Joint
import MldsaGkr.Reduction.GadgetLayer

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section
set_option maxRecDepth 8192

private theorem horner_sum {n : Nat} (a : Fin n → E) (s : E) :
    polyEval (List.ofFn a) s = ∑ i, a i * s ^ i.val := by
  rw [polyEval_eq_sum_range, List.length_ofFn, ←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some]

private theorem horner_ofFn (a : Fin 47 → E) (s : E) :
    polyEval (List.ofFn a) s = (FixedProjection.message a).eval s := by
  rw [horner_sum]
  simp only [FixedProjection.message, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

def gadgetStartSpecAll (f : TerminalDraw.Family) {p : Nat} (hp : p ≤ 53) (carry : Prop)
    (a : TerminalDraw.Table E (f.instanceBits p) (Nat.clog 2 f.live)) :
    Spec (sampleChallenges (f.startBits p))
      (fun _ => carry ∨ ∃ b j, a b j ≠ TerminalDraw.prescribed f.live b j)
      (fun xs _ => xs.length = f.startBits p ∧ (carry ∨
        let pt := fun i : Fin (f.startBits p) => xs.getD i 0
        MvPolynomial.eval pt (TerminalDraw.mle a) ≠
          TerminalDraw.publicValue (k := f.instanceBits p) (t := Nat.clog 2 f.live) f.live pt))
      εmsg (rawError (f.startBits p)) 0 := by
  let k := f.startBits p
  let good := fun xs : List E => xs.length = k ∧ (carry ∨
    let pt := fun i : Fin k => xs.getD i 0
    MvPolynomial.eval pt (TerminalDraw.mle a) ≠
      TerminalDraw.publicValue (k := f.instanceBits p) (t := Nat.clog 2 f.live) f.live pt)
  have pos : (0 : ℝ≥0∞) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have small : rawError k < 1 := by
    apply LeanVM.Protocol.EndToEnd.Sound.div_card_lt_one
    cases f
    · change p+13+7 ≤ _; lia
    · change p+12+7 ≤ _; lia
    · change p+10+7 ≤ _; lia
    · change p+10+6 ≤ _; lia
  apply (Spec.ofNoMove (p := sampleChallenges k) (Post := fun xs _ => good xs) (T := 0)
    (fun hr ha => (samplesOnly_sampleN k).noMove hr ha) small _).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp [k]) le_rfl
  intro h hw
  unfold escRet
  rw [Whir.Sound.retExp_sampleN]
  have val (z : Fin k → E) : (fun i : Fin k => (List.ofFn z).getD i 0) = z := by
    funext i; simp [List.getD_eq_getElem?_getD, i.isLt]
  simp only [good, List.length_ofFn, true_and, val]
  rcases hw with hc | bad
  · simp [hc]
  · have raw := TerminalDraw.family_bad_terminal_draws_le f p a bad
    let N := (univ.filter (fun z : Fin k → E => MvPolynomial.eval z (TerminalDraw.mle a) =
      TerminalDraw.publicValue (k := f.instanceBits p) (t := Nat.clog 2 f.live) f.live z)).card
    have cp : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    have bound : N * Fintype.card E ≤ k * Fintype.card E ^ k := by
      exact_mod_cast (div_le_div_iff₀ (pow_pos cp _) cp).mp raw
    have sum_le : (∑ z : Fin k → E, if carry ∨ MvPolynomial.eval z (TerminalDraw.mle a) ≠
        TerminalDraw.publicValue (k := f.instanceBits p) (t := Nat.clog 2 f.live) f.live z
        then (0 : ℝ≥0∞) else 1) ≤ N := by
      unfold N
      rw [card_filter, Nat.cast_sum]
      apply sum_le_sum
      intro z _
      split_ifs <;> simp_all
    calc
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ k * N := by gcongr
      _ ≤ rawError k := by
        have hc : (Fintype.card E : NNReal) ≠ 0 := by simp
        have real : (N : NNReal) / (Fintype.card E : NNReal) ^ k ≤ k / (Fintype.card E : NNReal) := by
          apply (div_le_div_iff₀ (pow_pos (pos_iff_ne_zero.mpr hc) _) (pos_iff_ne_zero.mpr hc)).mpr
          exact_mod_cast bound
        rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
        simpa only [ENNReal.coe_div hc, ENNReal.coe_div (pow_ne_zero _ hc), ENNReal.coe_pow,
          ENNReal.coe_natCast, rawError] using ENNReal.coe_le_coe.mpr real

def gadgetPackSpec {I : Type*} [Fintype I] (carry : Prop) (w : I → E) (l h : I → PairRow E)
    (c r u v : E) :
    let q := pairPoly w l h
    Spec sampleChallenge (fun _ => carry ∨ c ≠ ProductTreeStep.blend r (q.eval 0) (q.eval 1))
      (fun x _ => carry ∨ polyEval [c+r*(u+v),u,v] x ≠ q.eval x) εmsg (rawError 3) 0 := by
  apply agreementSpec
  intro bad
  have dec (x : E) : polyEval [c+r*(u+v),u,v] x = (ProductTreeStep.received c r u v).eval x := by
    simp [polyEval, ProductTreeStep.received, ProductTreeStep.quad]
    ring
  simpa only [dec, ProductTreeStep.agreeing, Move.numerator, Nat.reduceAdd] using pack_round_bad_le w l h c r u v bad

def gadgetPositionSpec {I : Type*} [Fintype I] (carry : Prop) (κ : E) (l h : I → PositionRow E)
    (c a b d : E) :
    let q := posPoly κ l h
    Spec sampleChallenge (fun _ => carry ∨ c ≠ q.eval 0 + q.eval 1)
      (fun x _ => carry ∨ polyEval [a,c+sumE [b,d],b,d] x ≠ q.eval x) εmsg (rawError 3) 0 := by
  apply agreementSpec
  intro bad
  have ne : ordinary c a b d ≠ posPoly κ l h := fun e =>
    bad (e ▸ (ordinary_endpoint c a b d).symm)
  apply (card_le_card _).trans (position_round_bad_le κ l h c a b d bad)
  intro x hx
  apply (Sumcheck.mem_agreement ne x).mpr
  have dec : polyEval [a,c+sumE [b,d],b,d] x = (ordinary c a b d).eval x := by
    simp [polyEval, sumE, ordinary, ProductTreeStep.quad]
    ring
  exact dec.symm.trans (mem_filter.mp hx).2

def gadgetOperandSpec (T : ℝ≥0∞) (carry : Prop) (κ w c : E) (t actual : Fin 3 → E)
    (pass : w * (κ*t 0 + t 1*t 2) = c) :
    Spec sampleChallenge (fun _ => carry ∨ c ≠ w * (κ*actual 0 + actual 1*actual 2))
      (fun b _ => carry ∨ t 0 + b*(t 1 + b*t 2) ≠ batch actual b) εmsg (rawError 2 + T) T := by
  apply sampleCountTail
  rintro (hc | bad)
  · simp [hc]
  have ne : Sumcheck.powers t ≠ Sumcheck.powers actual := by
    intro e
    have eq : t = actual := funext fun i => by rw [←Sumcheck.powers_coeff t i, e, Sumcheck.powers_coeff]
    exact bad (eq ▸ pass.symm)
  apply (card_le_card _).trans (operand_beta_bad_le κ w c t actual pass bad)
  intro b hb
  apply (Sumcheck.mem_agreement ne b).mpr
  have dec : (Sumcheck.powers t).eval b = t 0 + b*(t 1+b*t 2) := by
    simp [Sumcheck.powers_eval, Fin.sum_univ_succ]; ring
  simp only [mem_filter, mem_univ, true_and] at hb
  exact dec.trans (Classical.byContradiction fun hn => hb (Or.inr hn))

def gadgetEmbeddingSpec {k live width : Nat} (carry : Prop) (L : Fin live → FixedProjection.Gate width)
    (B : FixedProjection.Predecessor k width) (r : Fin k → E) (a : Fin live → E)
    (μ : FixedProjection.Lane → E) (m : Fin 47 → E) (c : E) (pass : FixedProjection.wireProjection μ m = c) :
    Spec sampleChallenge (fun _ => carry ∨ c ≠ FixedProjection.incoming L B r a μ)
      (fun t _ => carry ∨ polyEval (List.ofFn m) (keccakLayerPoint t) ≠
        (FixedProjection.honest L B r a).eval (keccakLayerPoint t))
        εmsg (rawError 92) 0 := by
  apply (Spec.sampleE (T := 0) (rawError 92) _).mono (fun _ h => h) (fun _ _ h => h)
    le_rfl (by simp) le_rfl
  intro _ hw
  rcases hw with h | bad
  · simp [h]
  have ne : FixedProjection.message m ≠ FixedProjection.honest L B r a := by
    intro e
    apply bad
    rw [← pass,FixedProjection.wire_projection_eq,e,FixedProjection.honest_projection]
  have sz := KeccakGkr.sz_escape_layerPoint ne (FixedProjection.message_degree m)
    (FixedProjection.honest_degree L B r a)
  rw [Finset.card_filter,Nat.cast_sum]
  refine le_trans (b := avgE (fun t => indE ((FixedProjection.message m).eval (keccakLayerPoint t) =
      (FixedProjection.honest L B r a).eval (keccakLayerPoint t)))) ?_ ?_
  · apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro t _
    simp only [horner_ofFn]
    split_ifs with ht
    · simp
    · rw [indE_of (Classical.byContradiction fun hn => ht (Or.inr hn))]
      simp
  · simpa only [rawError,div_eq_mul_inv,KeccakGkr.errE] using sz

end
end MldsaGkr.Proof.Protocol
