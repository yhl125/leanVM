import MldsaGkr.Soundness.SetsFull.Sound

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
/-- Apply the statement theorem to any public list with the replayed digest. -/
theorem signatures (p : Params) (hp : Wide p) {n : Nat}
    (ok : Verifier.Sets.validCount (variant p hp) n)
    (rows : Fin n → Bridge.Sets.Record p) {x h}
    (digest : Verifier.innerBytes x = digestOfSet p n rows) (good : SetsRom.GoodCand p hp n x h) :
    ∃ q, SetsRom.selected p hp n h q ∧
      (PublicMatchesAndVerifiesSet p n rows (SetsRom.stackWords n q) ∨
        StatementPathCollisionSet p n rows (SetsRom.stackWords n q)) := by
  obtain ⟨q,pick,hg⟩ := (SetsRom.goodCand_iff p hp n x h).mp good
  rw [digest] at hg
  exact ⟨q,pick,(relation_fips_set p hp n ok.1 ((Verifier.Sets.native_preflight _ _).mp ok).2.1
    rows _ hg).2⟩

end MldsaGkr.Soundness.SetsFull
