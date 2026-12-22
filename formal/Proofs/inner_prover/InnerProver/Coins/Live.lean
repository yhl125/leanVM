import InnerProver.Coins.Collision

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

-- Joint mass with no capacity repeat. Never renormalize the surviving paths.
noncomputable def live {α : Type} (X : OracleComp KeccakCalls α) (l : Log) (e : α → Prop) :=
  Pr{let z ← (simulateQ loggedRO X).run l}[Clean z.2 ∧ e z.1]

variable {α β : Type} {l : Log} {x u : KeccakState} {b : ℝ≥0∞}

theorem live_map (X : OracleComp KeccakCalls α) (f : α → β) (l : Log) (e : β → Prop) :
    live (f <$> X) l e = live X l (fun a ↦ e (f a)) := by
  rw [live, simulateQ_map, StateT.run_map, prEvent_map]
  rfl

theorem live_never (X : OracleComp KeccakCalls α) (l : Log) {e : α → Prop}
    (h : ∀ a, ¬ e a) : live X l e ≤ b := by
  rw [live, prEvent_eq_zero_of_forall_mem_support _ _ (fun z _ hz ↦ h z.1 hz.2)]
  exact bot_le

theorem live_pure {a : α} {e : α → Prop} (h : ¬ e a) :
    live (pure a) l e ≤ b := by
  classical
  simp [live,h]

theorem live_bad (X : OracleComp KeccakCalls α) (e : α → Prop) (hl : ¬ Clean l) :
    live X l e ≤ b := by
  unfold live
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦
    hl (h.1.prefix (simulateQ_look_of_mem_support _ _ _ hz).1)]
  exact bot_le

theorem live_hit {k : KeccakState → OracleComp KeccakCalls α} {e : α → Prop}
    (h : lookF l x = some u) :
    live (callKeccakF1600 x >>= k) l e = live (k u) l e := by
  rw [live, callKeccakF1600, simulateQ_query_bind, StateT.run_bind]
  change Pr{let z ← (loggedRO (.inr x)).run l >>= fun p ↦
    (simulateQ loggedRO (k p.1)).run p.2}[Clean z.2 ∧ e z.1] = _
  rw [loggedRO_isLazySampler _ l]
  simp only [show logLookup l (.inr x) = some u from h, pure_bind]
  rfl

theorem live_new {k : KeccakState → OracleComp KeccakCalls α} {e : α → Prop}
    (h : lookF l x = none) (w : KeccakState → ℝ≥0∞)
    (avg : (∑ u, w u) / Fintype.card KeccakState ≤ b)
    (step : ∀ u, Clean (l ++ [.inr (x,u)]) → live (k u) (l ++ [.inr (x,u)]) e ≤ w u) :
    live (callKeccakF1600 x >>= k) l e ≤ b := by
  rw [live, callKeccakF1600, simulateQ_query_bind, StateT.run_bind]
  change Pr{let z ← (loggedRO (.inr x)).run l >>= fun p ↦
    (simulateQ loggedRO (k p.1)).run p.2}[Clean z.2 ∧ e z.1] ≤ _
  rw [loggedRO_isLazySampler _ l]
  simp only [show logLookup l (.inr x) = none from h, bind_assoc, pure_bind]
  let _ : MeasurableSpace ((Spec₂ Bytes Digest256 KeccakState KeccakState).Range (.inr x)) := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, SampleableType.evalDist_uniformSample,
    ProbabilityTheory.lintegral_uniformOn_univ]
  refine le_trans (ENNReal.div_le_div_right (Finset.sum_le_sum ?_) _) avg
  intro u _
  by_cases hc : Clean (l ++ [.inr (x,u)])
  · exact step u hc
  · exact live_bad _ _ hc

theorem live_const {k : KeccakState → OracleComp KeccakCalls α} {e : α → Prop}
    (h : lookF l x = none)
    (step : ∀ u, Clean (l ++ [.inr (x,u)]) → live (k u) (l ++ [.inr (x,u)]) e ≤ b) :
    live (callKeccakF1600 x >>= k) l e ≤ b :=
  live_new h (fun _ ↦ b) (avg_le_of_le fun _ ↦ le_rfl) step

-- Hash-only traffic can populate the other cache arbitrarily.
theorem live_hash {X : OracleComp KeccakCalls α} (hx : HOnly X)
    {k : α → OracleComp KeccakCalls β} {e : β → Prop}
    (step : ∀ a l', rightOf l' = rightOf l → live (k a) l' e ≤ b) :
    live (X >>= k) l e ≤ b := by
  induction X using OracleComp.inductionOn generalizing l with
  | pure a => rw [pure_bind]; exact step a _ rfl
  | query_bind t f ih =>
    rw [hOnly_query_bind] at hx
    cases t with
    | inr => contradiction
    | inl x =>
      rw [bind_assoc,live,simulateQ_query_bind,StateT.run_bind]
      change Pr{let z ← (loggedRO (.inl x)).run l >>= fun p ↦
        (simulateQ loggedRO (f p.1 >>= k)).run p.2}[Clean z.2 ∧ e z.1] ≤ _
      rw [loggedRO_isLazySampler _ l]
      beta_reduce
      cases h : logLookup l (.inl x) with
      | some v =>
        simp only [pure_bind]
        exact ih v (hx v) step
      | none =>
        simp only [bind_assoc,pure_bind]
        refine prEvent_bind_le_of_forall_le _ _ _ fun v ↦ ?_
        apply ih v (hx v)
        intro a l' hr
        exact step a l' (by simpa [logRecord] using hr)

-- Every earlier input used an available capacity. The latest output has not been used yet.
def Linked (l : Log) := ∀ y ∈ fIns l, capOf y ∈ seen l

structure Origin (l : Log) (u : KeccakState) : Prop where
  linked : Linked l
  mem : capOf u ∈ seen l
  fresh : Fresh l u

theorem Origin.hash {l' : Log} (h : Origin l u) (hr : rightOf l' = rightOf l) :
    Origin l' u := by
  constructor
  · simpa only [Linked,fIns,seen,fOuts,hr] using h.linked
  · simpa only [seen,fOuts,hr] using h.mem
  · simpa only [Fresh,fIns,hr] using h.fresh

theorem Origin.unused (h : Origin l u) (hx : capOf x = capOf u) : lookF l x = none :=
  (lookR_eq_none_iff _ _).mpr fun hm ↦ h.fresh x hm hx

theorem next_origin (link : Linked l) (hx : capOf x ∈ seen l)
    (hc : Clean (l ++ [.inr (x,u)])) : Origin (l ++ [.inr (x,u)]) u := by
  have used : ∀ y ∈ fIns (l ++ [.inr (x,u)]), capOf y ∈ seen l := by
    intro y hy
    rw [fIns_append_inr,List.mem_append,List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact link _ hy
    · exact hx
  refine ⟨fun y hy ↦ ?_, ?_, fun y hy he ↦ (clean_append.mp hc).2 (he ▸ used y hy)⟩
  · rw [seen_append]; exact List.mem_append_left _ (used _ hy)
  · simp [seen_append]

end MldsaGkr.Prover.Coins
