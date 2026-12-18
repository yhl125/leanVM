import MldsaGkr.Proof.Keccak.Spec
import LeanVM.Prover.Keccak.Reduction

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.Whir.Complete LeanVM.Prover.KeccakGkr Finset

variable (n : StatementTree.Shape) (g : Records.Stack n.size)
variable {inst out a : List E}

set_option maxHeartbeats 800000 in
theorem honest_lane_claims (ho : out.length = 25) (ha : a.length = 5)
    (ok : ZeroOn (delta n g) [] (n.depth+13)) (wire : wireTrue n g inst out) :
    OutTrue (height n) (qk n g) inst (Verifier.laneClaim a out) ∧
    MidTrue (height n) (qk n g) inst (Verifier.laneClaim a out).1 ∧
    InTrue (height n) (qk n g) inst ([],0) := by
  have good (x u : ℕ) (hx : x < 2^height n) (hu : u < 64) : deltaAt n g x u = 0 := by
    rw [← delta_index n g x u hx]
    apply (zeroOn_nil ..).mp ok
    have dim : 2^(n.depth+13) = 2^(height n)*64 := by rw [show n.depth+13 = height n+6 by rfl, pow_add]; rfl
    rw [dim]
    exact lt_of_lt_of_le (show x + 2^height n*u < 2^height n*(u+1) by rw [Nat.mul_succ]; lia)
      (Nat.mul_le_mul_left (2^height n) hu)
  rw [← and_assoc]
  refine ⟨(lane_zero_full n g ho ha).mp ?_,empty_in_true ..⟩
  constructor <;> rw [zeroOn_full _ ha] <;> apply sum_eq_zero <;> intro l _
  · unfold outDelta win
    by_cases hl : l < 25
    · simp only [Nat.zero_le,true_and,hl,↓reduceIte,Nat.sub_zero,wire _ hl]
      refine mul_eq_zero.mpr (.inr ?_)
      rw [add_eq_zero_iff_E]
      unfold laneAt stepMle
      apply sum_congr rfl
      intro x hx
      have h := good x (2*l+1) (mem_range.mp hx) (by lia)
      simp only [deltaAt,show (2*l+1)/2 = l by lia,hl,show (2*l+1)%2 ≠ 0 by lia,
        ↓reduceIte,add_eq_zero_iff_E] at h
      exact congrArg (eqAt inst x * ·) h
    · simp [hl]
  · unfold midDelta win
    by_cases hl : l < 25
    · simp only [Nat.zero_le,true_and,hl,↓reduceIte,Nat.sub_zero]
      refine mul_eq_zero.mpr (.inr ?_)
      rw [add_eq_zero_iff_E]
      unfold laneAt stepMle
      apply sum_congr rfl
      intro x hx
      have h := good x (2*l) (mem_range.mp hx) (by lia)
      simp only [deltaAt,show (2*l)/2 = l by lia,hl,Nat.mul_mod_right,
        ↓reduceIte,add_eq_zero_iff_E] at h
      simp only [laneWord,lane_inState _ _ 1 x hl,segState,Nat.mul_zero] at h ⊢
      exact congrArg (eqAt inst x * ·) h
    · simp [hl]

theorem follows_lanes (hi : inst.length = height n) (ho : out.length = 25) (ha : a.length = 5)
    (ok : ZeroOn (delta n g) [] (n.depth+13)) (wire : wireTrue n g inst out) (cs : Commits) :
    Follows (fun cs' b res => cs' = cs ∧ b = res ∧ slicesTrue (height n) (qk n g) res.1 res.2)
      (hKeccak (n.depth+3) (qk n g) inst (Verifier.laneClaim a out) ([],0))
      (verifyKeccak (height n) inst (Verifier.laneClaim a out) ([],0)) cs := by
  obtain ⟨o,m,i⟩ := honest_lane_claims n g ho ha ok wire
  exact follows_keccak (n.depth+3) _ hi (lane_length a out) o m i cs

theorem corr_lanes {col : ℕ → K} (agree : ColAgree (n.depth+3) col (qk n g))
    (hi : inst.length = height n) (a out : List E) :
    LeanVM.Prover.Corr (fun _ _ => True)
      (keccakProve col (n.depth+3) inst (Verifier.laneClaim a out) ([],0))
      (hKeccak (n.depth+3) (qk n g) inst (Verifier.laneClaim a out) ([],0)) :=
  corr_keccak agree hi _ _ (lane_length a out)

end MldsaGkr.Proof.Keccak
