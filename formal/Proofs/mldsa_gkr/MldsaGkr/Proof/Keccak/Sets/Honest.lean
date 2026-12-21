import MldsaGkr.Proof.Keccak.Sets.Spec
import LeanVM.Prover.Keccak.Reduction

namespace MldsaGkr.Proof.Keccak.Sets
open MldsaGkr.Bridge LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.Whir.Complete LeanVM.Prover.KeccakGkr Finset

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)

variable (p : Params) (hp : Wide p) (n : StatementTree.Shape) (g : Bridge.Sets.Stack (2^n.depth))
variable {inst out a : List E}

set_option maxHeartbeats 800000 in
theorem honest_lane_claims (ho : out.length = 25) (ha : a.length = 5)
    (ok : ZeroOn (delta p hp n g) [] ((Verifier.Sets.height (variant p hp) n)+6)) (wire : wireTrue p hp n g inst out) :
    OutTrue (Verifier.Sets.height (variant p hp) n) (qk n g) inst (Verifier.laneClaim a out) ∧
    MidTrue (Verifier.Sets.height (variant p hp) n) (qk n g) inst (Verifier.laneClaim a out).1 ∧
    InTrue (Verifier.Sets.height (variant p hp) n) (qk n g) inst ([],0) := by
  let h := Verifier.Sets.height (variant p hp) n
  have good (x u : ℕ) (hx : x < 2^h) (hu : u < 64) : deltaAt p hp n g x u = 0 := by
    rw [← delta_index p hp n g x u hx]
    apply (zeroOn_nil ..).mp ok
    have dim : 2^(h+6) = 2^h*64 := by rw [pow_add]; rfl
    rw [dim]
    exact lt_of_lt_of_le (show x + 2^h*u < 2^h*(u+1) by rw [Nat.mul_succ]; lia)
      (Nat.mul_le_mul_left (2^h) hu)
  rw [← and_assoc]
  refine ⟨(lane_zero_full p hp n g ho ha).mp ?_,empty_in_true ..⟩
  constructor <;> rw [zeroOn_full _ ha] <;> apply sum_eq_zero <;> intro l _
  · unfold outDelta win
    by_cases hl : l < 25
    · simp only [Nat.zero_le,true_and,hl,↓reduceIte,Nat.sub_zero,wire _ hl]
      refine mul_eq_zero.mpr (.inr ?_)
      rw [add_eq_zero_iff_E]
      delta laneAt stepMle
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
      delta laneAt stepMle
      apply sum_congr rfl
      intro x hx
      have h := good x (2*l) (mem_range.mp hx) (by lia)
      simp only [deltaAt,show (2*l)/2 = l by lia,hl,Nat.mul_mod_right,
        ↓reduceIte,add_eq_zero_iff_E] at h
      simp only [laneWord,lane_inState _ _ 1 x hl,segState,Nat.mul_zero] at h ⊢
      exact congrArg (eqAt inst x * ·) h
    · simp [hl]

theorem follows_lanes (hi : inst.length = (Verifier.Sets.height (variant p hp) n)) (ho : out.length = 25) (ha : a.length = 5)
    (ok : ZeroOn (delta p hp n g) [] ((Verifier.Sets.height (variant p hp) n)+6)) (wire : wireTrue p hp n g inst out) (cs : Commits) :
    Follows (fun cs' b res => cs' = cs ∧ b = res ∧ slicesTrue (Verifier.Sets.height (variant p hp) n) (qk n g) res.1 res.2)
      (hKeccak (Verifier.Sets.laneArg (variant p hp) n.depth + 3) (qk n g) inst (Verifier.laneClaim a out) ([],0))
      (verifyKeccak (Verifier.Sets.height (variant p hp) n) inst (Verifier.laneClaim a out) ([],0)) cs := by
  obtain ⟨o,m,i⟩ := honest_lane_claims p hp n g ho ha ok wire
  have he : (Verifier.Sets.laneArg (variant p hp) n.depth + 3)+4 = (Verifier.Sets.height (variant p hp) n) :=
    Verifier.Sets.lane_height (variant p hp) n.depth
  rw [← he] at o m i ⊢
  exact follows_keccak (Verifier.Sets.laneArg (variant p hp) n.depth + 3) _ (hi.trans he.symm) (lane_length a out) o m i cs

theorem corr_lanes {col : ℕ → K} (agree : ColAgree (Verifier.Sets.laneArg (variant p hp) n.depth + 3) col (qk n g))
    (hi : inst.length = (Verifier.Sets.height (variant p hp) n)) (a out : List E) :
    LeanVM.Prover.Corr (fun _ _ => True)
      (keccakProve col (Verifier.Sets.laneArg (variant p hp) n.depth + 3) inst (Verifier.laneClaim a out) ([],0))
      (hKeccak (Verifier.Sets.laneArg (variant p hp) n.depth + 3) (qk n g) inst (Verifier.laneClaim a out) ([],0)) :=
  corr_keccak agree (hi.trans (Verifier.Sets.lane_height (variant p hp) n.depth).symm) _ _ (lane_length a out)

end MldsaGkr.Proof.Keccak.Sets
