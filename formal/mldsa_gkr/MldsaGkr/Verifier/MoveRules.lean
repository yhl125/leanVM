import MldsaGkr.Verifier.Linear

namespace MldsaGkr.Verifier

variable {α β : Type}
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound

def grindCap (_n p : Nat) := max LeanVM.Protocol.EndToEnd.Sound.grindCap (10+p)

abbrev NoCommit (B : Nat) {α : Type} (P : VerifierProgram α) :=
  Moves (· ≤ B) False (fun _ => True) (fun _ => False) P

set_option maxHeartbeats 2000000

attribute [local irreducible] Moves readScalars sampleChallenges sumcheck require verifyKeccak grindProofOfWork

private theorem mapMoves {B} {f : α → VerifierProgram β} (hf : ∀ x, NoCommit B (f x)) :
    ∀ xs : List α, NoCommit B (xs.mapM f)
  | [] => Moves.pure trivial
  | a::as => by
    rw [List.mapM_cons]
    exact Moves.seq' (hf a) fun _ _ => Moves.seq' (mapMoves hf as) fun _ _ => Moves.pure trivial

private theorem foldMoves {B} {f : β → α → VerifierProgram β} (hf : ∀ b a, NoCommit B (f b a)) :
    ∀ (xs : List α) (b : β), NoCommit B (xs.foldlM f b)
  | [], _ => Moves.pure trivial
  | a::as, b => Moves.seq' (hf b a) fun x _ => foldMoves hf as x

private theorem readMoves (B k : Nat) : NoCommit B (readScalars k) :=
  (Moves.readN k).mono (fun _ h => h) id (fun _ _ => trivial) (fun _ h => h)

private theorem small {B v : Nat} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B)
    (h : v ≤ 2^20) : v ≤ 2^(B+3) := le_two_pow_of_le hB h

private theorem grindOne {B x} {f : E → VerifierProgram α} (h : x ≤ 2^(B+3))
    (hf : ∀ e, NoCommit B (f e)) : NoCommit B (do
      grindProofOfWork (grindingBits x)
      let e ← sampleChallenge
      f e) :=
  Moves.seq (Moves.grindP fun _ => grindingBits_le_of h)
    (fun _ _ => Moves.seq' Moves.sampleE fun e _ => hf e)
    (fun _ _ _ => Moves.startsSample_sampleChallenge _)

private theorem grindMany {B x k} {f : List E → VerifierProgram α} (h : x ≤ 2^(B+3))
    (hk : k ≠ 0) (hf : ∀ es, NoCommit B (f es)) : NoCommit B (do
      grindProofOfWork (grindingBits x)
      let es ← sampleChallenges k
      f es) :=
  Moves.seq (Moves.grindP fun _ => grindingBits_le_of h)
    (fun _ _ => Moves.seq' (Moves.sampleN _) fun es _ => hf es)
    (fun _ _ _ => Moves.startsSample_sampleChallenges hk _)

theorem shapeMoves (B n p : Nat) : NoCommit B (shapeFrag n p) := by
  unfold shapeFrag
  exact Moves.seq' (Moves.readN _) fun _ _ =>
    (Moves.require _).mono (fun _ h => h) id (fun _ _ => trivial) (fun _ h => h)

private theorem levelMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B) :
    ∀ i c, NoCommit B (productLevels i c)
  | 0, _ => Moves.pure trivial
  | i+1, (point,value) => by
    unfold productLevels
    exact Moves.seq' (moves_sumcheck_le (small hB (by decide)) _ _) fun (x,v) _ =>
      Moves.seq' Moves.readE fun _ _ => Moves.seq' Moves.readE fun _ _ =>
      Moves.seq' (Moves.require _) fun _ _ => Moves.seq' Moves.sampleE fun _ _ => levelMoves hB i _

theorem productMoves (n p : Nat) : NoCommit (grindCap n p) (productFrag p) := by
  have hB := Nat.le_max_left LeanVM.Protocol.EndToEnd.Sound.grindCap (10+p)
  have hβ : 2^p*5720 ≤ 2^(grindCap n p + 3) := calc
    _ ≤ 2^p * 2^13 := Nat.mul_le_mul_left _ (by decide)
    _ = 2^(p+13) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold grindCap; lia)
  unfold productFrag
  exact grindOne hβ fun _ => Moves.seq' (Moves.readN _) fun _ _ =>
    Moves.seq' (Moves.require _) fun _ _ =>
    Moves.seq' (mapMoves (fun (_,_) => levelMoves hB _ _) _) fun _ _ => Moves.pure trivial

theorem rowMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B) (p : Nat)
    (hp : p ≤ 24) (β : E) (leaves : List PointClaim) : NoCommit B (rowcheckFrag p β leaves) := by
  unfold rowcheckFrag
  exact grindMany (small hB (by lia)) (by lia) fun _ =>
    Moves.seq' Moves.sampleE fun _ _ =>
    Moves.seq' (moves_sumcheck_le (small hB (by decide)) _ _) fun (_,_) _ =>
    Moves.seq' (mapMoves (fun (t : Data.RowTemplate) => readMoves B (t.columns-t.views)) Data.rowTemplates) fun _ _ =>
    Moves.seq' (Moves.readN _) fun _ _ => Moves.seq' (Moves.require _) fun _ _ => Moves.pure trivial

theorem keccakMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B) (p : Nat)
    (hp : p ≤ 24) : NoCommit B (keccakFrag p) := by
  unfold keccakFrag
  apply grindMany (small hB (by lia)) (by lia)
  intro inst
  apply Moves.seq' (Moves.readN 25)
  intro out _
  apply Moves.seq' (moves_verifyKeccak_le hB _ _ _)
  rintro ⟨m,pt,sv⟩ _
  dsimp only
  split <;> first | exact Moves.pure trivial | exact Moves.fail

private theorem fixedMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B) (w layer c) :
    NoCommit B (fixedLayer w layer c) := by
  unfold fixedLayer
  exact Moves.seq' (Moves.readN productBits) fun _ _ => Moves.seq' (Moves.require _) fun _ _ =>
    grindOne (small hB (by decide)) fun _ =>
    Moves.seq' (moves_sumcheck_le (small hB (by decide)) _ _) fun (_,_) _ =>
    Moves.seq' (moves_sumcheck_le (small hB (by decide)) _ _) fun (_,_) _ =>
    Moves.seq' Moves.readE fun _ _ => Moves.seq' Moves.readE fun _ _ =>
    Moves.seq' Moves.readE fun _ _ => Moves.seq' (Moves.require _) fun _ _ =>
    grindOne (small hB (by decide)) fun _ => Moves.pure trivial

private theorem selectionMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B) (p w c) :
    NoCommit B (selectionLayer p w c) := by
  unfold selectionLayer
  exact Moves.seq' (moves_sumcheck_le (small hB (by decide)) _ _) fun (_,_) _ => Moves.pure trivial

private theorem gadgetWithMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B)
    (p : Nat) (hp : p ≤ 24) (f : Family) (layers inputs extra) (he : extra ≤ 3)
    (hw : log2Ceil (layers.getLast?.getD []).length ≤ 8) :
    NoCommit B (gadgetWith p f layers inputs extra) := by
  unfold gadgetWith
  apply grindMany (small hB (by lia)) (by lia)
  intro r
  apply Moves.seq' Moves.readE
  intro value _
  apply Moves.seq' (Moves.require _)
  intro _ _
  refine Moves.seq' (foldMoves (B := B) (fun c (layer, i) => ?_) _ _) ?_
  · intro c _
    apply Moves.ite
    · exact fun _ => Moves.pure trivial
    · exact fun _ => Moves.seq' (Moves.readN 8) fun _ _ =>
        Moves.seq' (Moves.require _) fun _ _ => Moves.pure trivial
  · dsimp only
    split
    · exact selectionMoves hB _ _ _
    · exact fixedMoves hB _ _ _

theorem gadgetMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B)
    (p : Nat) (hp : p ≤ 24) (f : Family) : NoCommit B (gadgetFrag p f) := by
  cases f <;> exact gadgetWithMoves hB p hp _ _ _ _ (by decide) (by decide +kernel)

theorem linearMoves {B} (hB : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ B) (n p : Nat)
    (hp : p ≤ 24) (d os k cs) : NoCommit B (lincheckFrag n p d os k cs) := by
  unfold lincheckFrag
  exact grindMany (small hB (by lia)) (by decide) fun _ =>
    Moves.seq' (Moves.sampleN _) fun _ _ => Moves.seq' Moves.sampleE fun _ _ =>
    Moves.seq' (moves_sumcheck_le (small hB (by decide)) _ _) fun (_,_) _ =>
    Moves.seq' (Moves.readN 64) fun _ _ => Moves.seq' (Moves.require _) fun _ _ => Moves.pure trivial

end MldsaGkr.Verifier
