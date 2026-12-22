import InnerProver.Coins.Search
import InnerProver.Coins.Tape

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open LeanVM.Prover (Tree findNonceM)

variable {α : Type} {sp : Sponge} {l : Log} {e : α → Prop}

-- An observation always tags the scalar 1. It uses one fresh call only when full.
theorem live_observe {x : E} {k : Sponge → OracleComp KeccakCalls α}
    (hs : ProverSp sp) (ho : Origin l sp.state) (hg : sp.ground = none)
    (step : ∀ sp' l', ProverSp sp' → Origin l' sp'.state → sp'.ground = none →
      live (k sp') l' e ≤ mass) :
    live (Compile.absorb callKeccakF1600 sp x dsObserve >>= k) l e ≤ mass := by
  unfold Compile.absorb
  split
  · simp only [duplex,bind_assoc,pure_bind]
    refine live_const (ho.unused (capOf_duplexInput sp)) fun u hc ↦ ?_
    exact step _ _ ⟨by simp,by simp [dsObserve]⟩
      (next_origin ho.linked (by rw [capOf_duplexInput]; exact ho.mem) hc) hg
  · rename_i h4
    simp only [pure_bind]
    refine step _ _ ⟨?_,?_⟩ ho hg
    · simp only [List.length_append,List.length_cons,List.length_nil]
      have := hs.1
      unfold rateScalars at h4
      omega
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hs.2 _ hy
      · obtain rfl := List.mem_singleton.mp hy
        rfl

noncomputable def budget (i : ℕ) (sp : Sponge) : ℝ≥0∞ :=
  match sp.ground with
  | none => mass
  | some c => charge i c

theorem live_squeeze {k : E × Sponge → OracleComp KeccakCalls α}
    (hs : ProverSp sp) (ho : Origin l sp.state) (i : ℕ)
    (step : ∀ c sp' l', ProverSp sp' → Origin l' sp'.state → sp'.ground = none →
      live (k (c,sp')) l' e ≤ charge i c) :
    live (squeeze callKeccakF1600 sp >>= k) l e ≤ budget i sp := by
  cases hg : sp.ground with
  | some c =>
    simp only [squeeze,hg,pure_bind,budget]
    exact step _ _ _ hs ho rfl
  | none =>
    simp only [squeeze,hg,duplex,bind_assoc,pure_bind,budget]
    refine live_new (ho.unused (capOf_duplexInput sp)) (fun u ↦ charge i (challengeOf u))
      ((sum_challengeOf_div _).le.trans (charge_avg i)) fun u hc ↦ ?_
    exact step _ _ _ ⟨by simp,by simp⟩
      (next_origin ho.linked (by rw [capOf_duplexInput]; exact ho.mem) hc) rfl

def zeroAt (i : ℕ) (r : Recorded) : Prop := r.2[i]? = some 0

-- i is fixed before sampling. At a grind the next squeeze is already paid by the scan.
theorem live_tapeFrom (S : Strategy) {f : ℕ} (hf : f ≤ 2^64)
    {P : VerifierProgram α} (hm : Moves17 P) (hs : ProverSp sp) (ho : Origin l sp.state)
    (hg : sp.ground = none ∨ P.StartsSample (fun _ ↦ False)) (h : List Ev)
    (cs : List (Tree × ℕ)) (i : ℕ) :
    live (tapeFrom callKeccak256 callKeccakF1600 S f P sp h cs) l (zeroAt i) ≤ budget i sp := by
  induction P generalizing sp l h cs i with
  | ret | fail =>
    rw [tapeFrom]
    exact live_pure (by simp [zeroAt])
  | read k ih =>
    have hg' : sp.ground = none := hg.resolve_right id
    rw [tapeFrom,budget,hg']
    refine live_observe hs ho hg' fun sp' l' hs' ho' hg'' ↦ ?_
    rw [live_map]
    simpa only [budget,hg''] using!
      ih (S.msg h) (hm _) hs' ho' (Or.inl hg'') (h ++ [.read (S.msg h)]) cs i
  | sample k ih =>
    rw [tapeFrom]
    refine live_squeeze hs ho i fun c sp' l' hs' ho' hg' ↦ ?_
    rw [live_map]
    cases i with
    | zero =>
      by_cases hc : c = 0
      · rw [charge,ite_eq_left rfl, ind_of hc]
        exact prEvent_le_one _
      · exact live_never _ _ (by simp [zeroAt,hc])
    | succ i =>
      simpa only [budget,hg',charge,Nat.succ_ne_zero,↓reduceIte,zeroAt,List.getElem?_cons_succ] using!
        ih c (hm _) hs' ho' (Or.inl hg') (h ++ [.sample c]) cs i
  | grind b k ih =>
    have hg' : sp.ground = none := hg.resolve_right id
    rw [tapeFrom,budget,hg']
    unfold findNonceM
    let next := fun (n : E) sp' ↦ (fun t : Recorded ↦ (t.1.map (n.toBytes ++ ·),t.2)) <$>
        tapeFrom callKeccak256 callKeccakF1600 S f k sp' (h ++ [.grind b]) cs
    have hw (x : E) (l' : Log) (u : KeccakState) (hu : Origin l' u) :
        live (next x (reply u).2) l' (zeroAt i) ≤ charge i (challengeOf u) := by
      unfold next
      rw [live_map]
      exact ih (sp := (reply u).2) hm.2.2 ⟨by simp [reply],by simp [reply]⟩ hu
        (Or.inr hm.2.1) (h ++ [.grind b]) cs i
    have bound := live_search (bits := b) (n := 0) (f := f) (sp := sp) (l := l)
      (le_trans hm.1 (by decide : 17 ≤ 64)) (by simpa using hf) i (Or.inl ⟨hs,ho⟩)
      (pure (none,[])) next (zeroAt i) (fun _ ↦ live_pure (by simp [zeroAt])) hw
    refine le_trans (le_of_eq ?_) bound
    apply congrArg (fun X ↦ live X l (zeroAt i))
    apply congrArg (fun g : Option E → OracleComp KeccakCalls Recorded ↦
      LeanVM.Prover.searchM callKeccakF1600 b sp 0 f >>= g)
    funext o
    cases o <;> rfl
  | commit ht w row k ih =>
    have hg' : sp.ground = none := hg.resolve_right id
    rw [tapeFrom,budget,hg']
    refine live_hash (hOnly_buildTreeM _ _) fun tree l' hr ↦
      live_observe hs (ho.hash hr) hg' fun _ _ hs0 ho0 hg0 ↦
      live_observe hs0 ho0 hg0 fun _ _ hs1 ho1 hg1 ↦ ?_
    rw [live_map]
    simpa only [budget,hg1] using! ih hm.2 hs1 ho1 (Or.inl hg1)
      (h ++ [.commit ht w (S.word h)]) (cs ++ [(tree,row)]) i
  | query j ps k ih =>
    have hg' : sp.ground = none := hg.resolve_right id
    rw [tapeFrom]
    split
    · exact live_pure (by simp [zeroAt])
    · rw [live_map]
      exact ih _ (hm _) hs ho (Or.inl hg') _ _ i

theorem live_draw (d : Digest256) (S : Strategy) {P : VerifierProgram Bool}
    (hm : Moves17 P) {f : ℕ} (hf : f ≤ 2^64) (i : ℕ) :
    live (tape d P S f) [] (zeroAt i) ≤ mass := by
  simp only [tape,Proof.Rom.innerSeed,Seed.run,Seed.hsRun,pure_bind]
  refine live_const (by rfl) fun u hc ↦ ?_
  have ho := next_origin (l := []) (by simp [Linked,fIns])
    (by simp [capOf_seedInput,seen]) hc
  exact live_tapeFrom S hf hm ⟨by simp,by simp⟩ ho (Or.inl rfl) [] [] i

end MldsaGkr.Prover.Coins
