import MldsaGkr.Proof.Opening.Prices

namespace MldsaGkr.Proof.Opening

variable {α : Type}

open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

namespace Priced

variable {cap : Nat → Nat → ENNReal} {i : Nat} {w : List E → E} {μ ℓ₀ pre : Nat}
  {P P' : LevelCode} {B : List (Nat × Nat × Word) → TPred} {ε T : ENNReal}
  {hw : IsMultiaffine μ w} {hℓ : ℓ₀ ≤ μ}

private theorem branches {prog : VerifierProgram α} {Pr Po L} {test : Prop} [Decidable test]
    {yes : test → Spec prog Pr Po ε L T} {no : ¬test → Spec prog Pr Po ε L T}
    (a : ∀ h, Priced cap i (yes h)) (b : ∀ h, Priced cap i (no h)) :
    Priced cap i (dite test yes no) := by split <;> solve_by_elim

theorem checkNoMove (p : Prop) [Decidable p] : NoMoves (require p) := by
  unfold require
  split <;> constructor

private theorem countFolds (n : Nat) : ((List.replicate n foldOps).flatten).count .query = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]; rfl

theorem folds {X : CInv} {rb : RoundBounds P ε}
    (cost : ∀ j, (rb.N j : ENNReal) / Fintype.card E ^ 2 ≤ cap i 7)
    (n : Nat) (s : WhirState) (rs : List FoldRound) (hn : rs.length + n = P.ℓ) :
    Priced cap i (foldRoundsSpec μ ℓ₀ w i P pre B X hw hℓ rb n s rs hn) := by
  induction n generalizing s rs with
  | zero => exact noMove (NoMoves.ret _).noMove
  | succ n ih =>
    rw [foldRoundsSpec]
    apply congr
    apply bindFit (singleFoldFit _) (j := i) (by rfl)
    · unfold foldRoundSpec
      apply congr
      iterate 4 (apply bindFit Fits.scalar (j := i) rfl (read zero_le); intro)
      apply bindFit (Fits.grind _) (j := i) rfl (grind (by simpa only [add_zero, LeanVM.Parameters.Whir.foldGrindingBits] using cost rs.length))
      intro
      apply ofNoMove
    · intro r
      exact (ih _ _ _).bind fun _ => noMove (NoMoves.ret _).noMove

theorem tail {Φ : List E → E} {res : List E} {hε : eTail ≤ ε}
    (cost : ∀ j, eTail ≤ cap j 0) (n : Nat) (τ : List E) (target : E) :
    Priced cap i (tailSpec Φ res hε n τ target) := by
  induction n generalizing i τ target with
  | zero => exact noMove (NoMoves.ret _).noMove
  | succ n ih =>
    rw [tailSpec]
    apply congr
    apply bindFit (roundPolyFit 3 (by decide) (by decide) _ none) (j := i) rfl
    · unfold roundPolyInv
      apply bindFit Fits.scalar (j := i) rfl (read (by simpa only [add_zero] using cost i))
      intro
      apply bindFit (Fits.reads 1) (j := i) rfl (reads (by simpa only [add_zero] using cost i) _)
      intro
      exact bind (noMove (NoMoves.ret _).noMove) fun _ => noMove (NoMoves.ret _).noMove
    · intro
      apply bindFit Fits.sample (j := i) rfl (noMove noMoves_sampleE.noMove)
      intro
      exact (ih _ _).mono.bind fun _ => noMove (NoMoves.ret _).noMove

private theorem orInv {prog : VerifierProgram α} {Pr Po L} {S : Spec prog Pr Po ε L 0}
    {X hx} (h : Priced cap i S) : Priced cap i (orInvSpec S X hx) := by
  classical
  constructor
  intro h₀ l hl hn hm hd
  change (if X h₀ then 0 else S.V h₀ l) ≤ _
  split
  · exact zero_le
  · exact h.bound hl hn hm (hd.resolve_left ‹_›)

theorem finalTail {lv : LeanVM.Parameters.Whir.Level} {hlev F hB s rs}
    (hQ : eQuery P lv.queries ≤ cap i 17) (hT : ∀ j, eTail ≤ cap j 0) :
    Priced cap i (finalTailSpec μ ℓ₀ w i P pre B lv hw hℓ hlev (εmax := ε) F hB s rs) := by
  classical
  unfold finalTailSpec
  apply branches <;> intro he
  · apply bindFit (Fits.reads _) (j := i) (by simp [List.count_replicate]) (reads zero_le _)
    intro
    split_ifs
    on_goal 2 => exact dead.mono
    apply bindFit (Fits.grind _) (j := i) rfl (grind (by simpa only [add_zero, LeanVM.Parameters.Whir.queryGrindingBits] using hQ))
    intro
    apply bind (noMove ((noMoves_sampleQueriesAux _ _ _).bind fun _ =>
      (NoMoves.query fun _ => NoMoves.ret _).bind fun _ => checkNoMove _).noMove)
    intro _ _ _
    apply bind (orInv (tail hT _ _ _))
    intro _ _ _
    exact bind (noMove (checkNoMove _).noMove) fun _ => noMove (NoMoves.ret _).noMove
  · exact dead.mono

theorem midTail {lv next : LeanVM.Parameters.Whir.Level} {hlev hn M hB s rs k}
    {Post : α → List Ev → Prop} {cont}
    (hO : eOod P P' ≤ cap i 15) (hQ : eQuery P lv.queries + eLam P' lv.queries ≤ cap i 17)
    (hc : ∀ high s', Priced cap (i+1) (cont high s')) :
    Priced cap i (midTailSpec μ ℓ₀ w i P P' pre B μ lv next rfl hlev hn M hB s rs k
      (Post := Post) (εmax := ε) (T := T) cont) := by
  unfold midTailSpec
  apply branches <;> intro he
  · apply bindFit (commitFit _ _) (j := i) rfl (commit zero_le)
    intro
    apply bindFit (Fits.reads _) (j := i) (by simp [List.count_replicate]) (reads zero_le _)
    intro
    split_ifs
    on_goal 2 => exact dead.mono
    apply bindFit (Fits.grind _) (j := i) rfl (grind (by simpa only [add_zero, LeanVM.Parameters.Whir.oodGrindingBits] using hO))
    intro
    apply bindFit (Fits.draws _) (j := i) (by simp [List.count_replicate]) ofNoMove
    intro
    apply bindFit Fits.scalar (j := i) rfl (read zero_le)
    intro
    apply bindFit (Fits.grind _) (j := i) rfl (grind (by simpa only [add_zero, LeanVM.Parameters.Whir.queryGrindingBits] using hQ))
    intro
    apply bindFit (queriesFit _ _ _) (j := i) (by simp [Verifier.draws, List.count_replicate]) ofNoMove
    intro
    apply bindFit Fits.sample (j := i) rfl (noMove noMoves_sampleE.noMove)
    intro
    apply bindFit (queryFit _ _) (j := i+1) rfl (noMove (NoMoves.query fun _ => NoMoves.ret _).noMove)
    intro
    exact (hc _ _).mono
  · exact dead.mono

/-- Bounds on the two kinds of compound group in each fixed-table level. -/
def LadderPrices (cap : Nat → Nat → ENNReal) (codes : Nat → LevelCode) :
    Nat → List LeanVM.Parameters.Whir.Level → Prop
  | _, [] => True
  | i, [lv] => eQuery (codes i) lv.queries ≤ cap i 17
  | i, lv::next::rest => eOod (codes i) (codes (i+1)) ≤ cap i 15 ∧
      eQuery (codes i) lv.queries + eLam (codes (i+1)) lv.queries ≤ cap i 17 ∧
      LadderPrices cap codes (i+1) (next::rest)

theorem levels {codes : Nat → LevelCode} {rb : ∀ j, RoundBounds (codes j) ε}
    (hF : ∀ i j, ((rb i).N j : ENNReal) / Fintype.card E ^ 2 ≤ cap i 7)
    (hT : ∀ j, eTail ≤ cap j 0) :
    ∀ (cfg : List LeanVM.Parameters.Whir.Level) (i pre) {hA B hB s},
    LadderPrices cap codes i cfg → Priced cap i (levelsSpec hw hℓ rb cfg i pre hA B hB s)
  | [], _, _, _, _, _, _, _ => noMove NoMoves.fail.noMove
  | [lv], i, _, _, _, _, _, h => by
    rw [levelsSpec]
    apply mono
    apply bindFit (foldsFit _ _) (j := i) (by rw [countFolds, Nat.add_zero]) (folds (hF i) _ _ _ _)
    intro
    exact (finalTail h hT).mono.bind fun _ => noMove (NoMoves.ret _).noMove
  | lv::next::rest, i, _, _, _, _, _, h => by
    rw [levelsSpec]
    apply mono
    apply bindFit (foldsFit _ _) (j := i) (by rw [countFolds, Nat.add_zero]) (folds (hF i) _ _ _ _)
    intro
    split_ifs
    · apply mono
      apply midTail h.1 h.2.1
      intro high s'
      split_ifs
      on_goal 2 => exact dead.mono
      apply mono
      exact (levels hF hT (next::rest) (i+1) _ h.2.2).bind fun _ => noMove (NoMoves.ret _).noMove
    · exact dead.mono

end Priced
end MldsaGkr.Proof.Opening
