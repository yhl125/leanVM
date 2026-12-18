import MldsaGkr.Soundness.Initial
import MldsaGkr.Proof.Protocol.RingClaims

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal

def selectedSet (s : Schedule p) (H : List Ev) : Set (Column (16+p)) := {q | selected s H q}

private theorem left_size {s : Schedule p} (hs : Checked p s) (H : List Ev) :
    (selectedSet s H).Finite ∧
      (selectedSet s H).ncard ≤ s.ℓ₀ := by
  have sub : (selectedSet s H) ⊆ rootList s H := by
    rintro q ⟨z,y,_,hq⟩
    exact hq.1
  have hc := candidate_bound hs (wordOf (commits H) 0)
  exact ⟨hc.1.subset sub,(Set.ncard_le_ncard sub hc.1).trans hc.2⟩

theorem root_budget {s : Schedule p} (hs : Checked p s) : 513*s.ℓ₀ ≤ 2^64 :=
  (initial_bounds hs).2

theorem ring_cap {s : Schedule p} (hs : Checked p s) : rawError (6*s.ℓ₀) ≤ εmsg :=
  Protocol.raw_le (by have := root_budget hs; omega)

private theorem ring_error (l : Nat) : (l : ℝ≥0∞)*(2/Fintype.card E) = rawError (2*l) := by
  simp only [rawError,Nat.cast_mul,Nat.cast_ofNat,ENNReal.div_eq_inv_mul]
  ac_rfl

private theorem left_small {s : Schedule p} (hs : Checked p s) :
    (s.ℓ₀ : ℝ≥0∞) * (2/Fintype.card E) < 1 := by
  rw [ring_error]
  apply div_card_lt_one
  have := root_budget hs
  lia

noncomputable def ringA {p} (s : Schedule p) (hs : Checked p s) (H : List Ev)
    (G : Column (16+p) → Prop) (ra : List E) (sa : Fin 64 → E) (len : ra.length = 16+p) :
    Spec (ringAFrag ra (List.ofFn sa)) (RingPre (selectedSet s H) G (slices (p+10) ra) sa)
      (RingPost (selectedSet s H) G (fun a q => StackClaim.Holds (16+p) (claimA a) q))
      εmsg (rawError (6*s.ℓ₀)) (rawError (4*s.ℓ₀)) := by
  refine (ringSpec _ _ _ _ _ (L₀ := s.ℓ₀) (point := ra) ?_ (left_size hs H).1 (left_size hs H).2
    (left_small hs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl ?_ le_rfl
  · apply placedBad (μ := 16+p) (h := p+10) (pt := ra) (by lia) (by lia) sa claimA (fun _ => rfl)
    intro r x hx
    rw [show p+10+6 = 16+p by lia]
    exact full_weight _ hx
  · rw [ring_error,Protocol.raw_add, show 2*s.ℓ₀+4*s.ℓ₀=6*s.ℓ₀ by omega]

noncomputable def ringB {p} (s : Schedule p) (hs : Checked p s) (H : List Ev)
    (G : Column (16+p) → Prop) (rb : List E) (sb : Fin 64 → E) (len : rb.length = p+13) :
    Spec (ringBFrag rb (List.ofFn sb)) (RingPre (selectedSet s H) G (slices (p+7) rb) sb)
      (RingPost (selectedSet s H) G (fun b q => StackClaim.Holds (16+p) (claimB p b) q))
      εmsg (rawError (4*s.ℓ₀)) (eBatchOf 3 s.ℓ₀) := by
  refine (ringSpec _ _ _ _ _ (L₀ := s.ℓ₀) (point := rb) ?_ (left_size hs H).1 (left_size hs H).2
    (left_small hs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl ?_ le_rfl
  · apply placedBad (μ := 16+p) (h := p+7) (pt := rb) (by lia) (by lia) sb (claimB p) (fun _ => rfl)
    intro r x _
    exact (low_weight _ _ _).symm
  · rw [ring_error]
    change rawError (2*s.ℓ₀) + rawError (2*s.ℓ₀) ≤ rawError (4*s.ℓ₀)
    rw [Protocol.raw_add,show 2*s.ℓ₀+2*s.ℓ₀=4*s.ℓ₀ by omega]

end MldsaGkr
