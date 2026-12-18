import MldsaGkr.Bridge.BallChoices
import MldsaGkr.Bridge.BallCells
import MldsaGkr.Bridge.MatrixBinding
import MldsaGkr.Bridge.ConstraintWiring.Records

namespace MldsaGkr.Bridge.SamplerOperands
open Records StageZero MatrixBinding SamplerStreams MldsaGkr.Lattice MldsaGkr.Rows MLDSA.Spec
open MLDSA.Lemmas.ZEncoding

variable {p : Nat} {g : Stack (2^p)} {i : Fin (2^p)} {B : Boundary i}
  {ctilde ρ : Bytes} {z : IntPolyVec l} {h : Hint} {t1 : IntPolyVec k}

private theorem raw_prefix :
    BallChoices.ctilde (wordView g) i = (readField g i .sig).extract 0 32 := by
  simp only [BallChoices.ctilde, seed, record_eq]

/-- The placement and its current SparseBall layer read the same interleaved SampleIndex word. -/
private theorem sj_bit (t : Fin 39) (b : Nat) :
    BallCells.sj g i t.castSucc b = BallChoices.sjCol (wordView g) i t b := by
  exact (ConstraintWiring.raw_plane _ _ (by lia)).symm

variable (hs : sigDecode (readField g i .sig) = some (ctilde,z,h))
  (cap : 2^p ≤ 2^24) (ball : BallWiring (wordView g) i)
  (sc : BallChoices.RowWiring (wordView g) i) (bytes : BallChoices.ByteWiring (wordView g) i)
  (type2 : BallChoices.ExactProduct (p := p) (wordView g))

include hs cap ball sc bytes type2

private theorem placements :
    BallCells.SJInputs g i ((readField g i .sig).extract 0 32) ∧
      ∃ out, BallPrefix.ballPrefix ctilde = some out := by
  have prefixEq := ((sigDecode_shape _ (raw_lengths g i).2.2 _ _ _).mp hs).1
  constructor
  · rw [← raw_prefix]
    intro t
    obtain ⟨st, trace, _, hit, _, idx, sign⟩ := BallChoices.challenge_choices cap ball sc bytes type2 t
    refine ⟨st, trace, hit, ?_, ?_⟩
    · exact (bitValue_congr _ fun b _ => sj_bit t b).trans idx
    · rw [sj_bit t 8]
      exact sign
  · obtain ⟨out, done_, _⟩ := BallChoices.challenge_complete cap ball sc bytes type2
    exact ⟨out, by rwa [raw_prefix, ← prefixEq] at done_⟩

theorem committed_challenge_input (sb : BallCells.SBRows g i) (challengePolynomial : BallCells.ChallengePolynomial g B) :
    inputPoly (B.W 12) = toRq (SampleInBall ctilde) := by
  obtain ⟨inputs, out, done_⟩ := placements hs cap ball sc bytes type2
  exact BallCells.challenge_input hs sb inputs challengePolynomial out done_

end MldsaGkr.Bridge.SamplerOperands
