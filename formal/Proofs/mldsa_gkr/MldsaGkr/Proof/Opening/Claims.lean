import MldsaGkr.Verifier.Premises

namespace MldsaGkr.Proof.Opening

open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)

theorem inner_admissible {p : Nat} (_lo : 4 ≤ p) (hi : p ≤ 12) :
    LeanVM.Parameters.Whir.Admissible (16+p) 1 := by
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack
    LeanVM.Parameters.Whir.maxLogStack
  lia

theorem stackClaims_eq (p : Nat) (a b : RingResult) (outOfDomain : StackClaim) :
    stackClaims p a b outOfDomain = [claimB p b, claimA a, outOfDomain] := rfl

private theorem fold_zero (xs : List E) (a : E) :
    xs.foldl (fun v e => v * (1 + e)) a = eqEval (List.replicate xs.length 0) xs * a := by
  induction xs generalizing a with
  | nil => simp [eqEval]
  | cons e xs ih =>
    rw [List.foldl_cons, ih, List.length_cons, List.replicate_succ, Whir.Complete.eqEval_cons]
    ring

theorem low_weight (v : Nat) (w : List E → E) (x : List E) :
    (x.drop v).foldl (fun a e => a * (1 + e)) (w (x.take v)) =
      (⟨v, 0⟩ : Placement).eqAbove x * w (x.take v) := by
  rw [fold_zero, Placement.eqAbove, selectorPoint_eq_boolPoint]
  simp [boolPoint]

theorem full_weight {μ : Nat} (w : List E → E) {x : List E} (hx : x.length = μ) :
    (⟨μ, 0⟩ : Placement).eqAbove x * w (x.take μ) = w x := by
  rw [← low_weight, ← hx]
  simp

/-- The out-of-domain weight is multiaffine for any list of coordinates. -/
private theorem eqEval_multiaffine (z : List E) (n : ℕ) :
    IsMultiaffine n (eqEval z) := by
  intro l hl k hk X
  rcases le_or_gt z.length n with hz | hz
  · have hcut : ∀ m : List E, eqEval z m = eqEval z (m.take z.length) := fun m ↦ by
      unfold eqEval; rw [zipWith_take_right]
    rw [hcut, hcut (l.set k 0), hcut (l.set k 1)]
    rcases lt_or_ge k z.length with hkz | hkz
    · simp only [List.take_set]
      exact Whir.Sound.isMultiaffine_eqEval z _ (by simp [hl, hz]) k hkz X
    · have hset : ∀ Y, (l.set k Y).take z.length = l.take z.length := fun Y ↦
        List.take_set_of_le hkz
      rw [hset, hset, hset]
      ring
  · have hcut : ∀ m : List E, m.length = n → eqEval z m = eqEval (z.take n) m := fun m hm ↦ by
      unfold eqEval; rw [zipWith_take_left, hm]
    rw [hcut _ (by simp [hl]), hcut _ (by simp [hl]), hcut _ (by simp [hl])]
    have := Whir.Sound.isMultiaffine_eqEval (z.take n)
    rw [List.length_take_of_le hz.le] at this
    exact this l hl k hk X

theorem inner_claims_multiaffine {p : Nat} (a b : RingResult) (ra ca rb cb z : List E) (y : E)
    (ha : a.2 = fun x => ringWeight ra x ca) (hb : b.2 = fun x => ringWeight rb x cb) :
    ∀ c ∈ stackClaims p a b (oodClaim z y), IsMultiaffine (16+p) c.1 := by
  rw [stackClaims_eq]
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have hw : (claimB p b).1 = fun x =>
        (⟨p+13, 0⟩ : Placement).eqAbove x * b.2 (x.take (p+13)) :=
      funext (low_weight _ _)
    rw [hw, hb]
    exact Whir.Params.isMultiaffine_of_multilinear
      (isMultilinearFn_ringWeight _ ⟨p+13, 0⟩ rb cb)
  · change IsMultiaffine (16+p) a.2
    rw [ha]
    apply Whir.Params.isMultiaffine_of_multilinear
    intro x hx
    let w := fun t => ringWeight ra t ca
    calc
      _ = _ := (full_weight w hx).symm
      _ = _ := isMultilinearFn_ringWeight (16+p) ⟨16+p, 0⟩ ra ca x hx
      _ = _ := Finset.sum_congr rfl fun i _ =>
        congrArg (· * _) (full_weight w (length_boolPoint (16+p) i))
  · exact eqEval_multiaffine z _

end MldsaGkr.Proof.Opening
