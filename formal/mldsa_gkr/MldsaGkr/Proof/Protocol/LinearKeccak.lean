import MldsaGkr.Proof.Protocol.LinearMiddle
import MldsaGkr.Proof.Protocol.OpenShapes
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency KeccakGkr
open MldsaGkr.Bridge
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def headRow (n p : Nat) (i : Fin (2^p)) (j : Fin 1024) : SparseRow E p :=
  let t := heads.getD (j.val/32) 0
  wordRow p i (ConstraintWiring.iw t (j.val%32)) + blockRow n p i t (j.val%32)

def digestRow (p : Nat) (d : Verifier.Digest) (j : Fin 4) : SparseRow E p :=
  wordRow p 0 (ConstraintWiring.term 21 j) + literalRow p d[j].toNat

def laneRow (n p : Nat) (k : KeccakResult) (l : Fin 25) : SparseRow E p :=
  Pi.single none (k.out.getD l 0) + ∑ i ∈ range (2^p), ∑ t ∈ range 128,
    kernelTap k.inst (i+2^p*t) • outputRow n p i t l

theorem head_row_value (n : Verifier.Subject) (q : Keccak.Candidate n) (i : Fin (2^n.depth)) (j : Fin 1024) :
    rowValue (selectedStack n q) (headRow n.val n.depth i j) =
      Keccak.embedLane (headWord n (Keccak.stack n q) false i j) +
      Keccak.embedLane (headWord n (Keccak.stack n q) true i j) := by
  rw [headRow,map_add,physical_word n q _ _ i.isLt,physical_block n q _ _ _ i.isLt]
  unfold headWord
  simp only [Bool.false_eq_true,ite_false,ite_true,templateBlock_eq]
  rfl

theorem digest_row_value (n : Verifier.Subject) (q : Keccak.Candidate n) (d : Verifier.Digest) (j : Fin 4) :
    rowValue (selectedStack n q) (digestRow n.depth d j) =
      Keccak.embedLane (digestWord n (Keccak.stack n q) false (innerBytes d) j) +
      Keccak.embedLane (digestWord n (Keccak.stack n q) true (innerBytes d) j) := by
  rw [digestRow,map_add,physical_word n q _ _ (Nat.two_pow_pos _)]
  simp only [digestWord,Bool.false_eq_true,ite_false,ite_true,Keccak.digest_lane]
  congr 1
  change rowValue _ (Pi.single none _) = _
  have eq (v : E) : rowValue (selectedStack n q) (Pi.single none v) = v := by simp [rowValue,lhs]
  rw [eq,←Keccak.embed_lit]
  simp

theorem lane_row_value (n : Verifier.Subject) (q : Keccak.Candidate n) (k : KeccakResult) (l : Fin 25) :
    rowValue (selectedStack n q) (laneRow n.val n.depth k l) =
      k.out.getD l 0 + Keccak.laneValue n (Keccak.stack n q) k.inst l := by
  rw [laneRow,map_add,map_sum,Keccak.laneValue,←n.toHeaderShape.pow_depth]
  have con (v : E) : rowValue (selectedStack n q) (Pi.single none v) = v := by simp [rowValue,lhs]
  rw [con]
  apply congrArg (k.out.getD l 0 + ·)
  apply sum_congr rfl
  intro i hi
  rw [map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul,physical_output n q _ _ _ (mem_range.mp hi),←Keccak.split_output,Keccak.output_embed]
  rfl

theorem rhs_disagrees {p} (g : Records.Stack (2^p)) (q : SparseRow E p) : q none ≠ lhs g q ↔ rowValue g q ≠ 0 :=
  not_congr add_eq_zero_iff_E.symm

theorem embedded_disagrees (a b : UInt64) : Keccak.embedLane a + Keccak.embedLane b ≠ 0 ↔ a ≠ b := by
  rw [ne_eq,add_eq_zero_iff_E]
  exact not_congr (pinE_embed.injective.eq_iff.trans UInt64.toBitVec_inj)

theorem wire_failure (n : Verifier.Subject) (q : Keccak.Candidate n) (d : Verifier.Digest)
    (rows : Claims (SparseRow E n.depth) n.depth) (head : rows.head = headRow n.val n.depth)
    (digest : rows.digest = digestRow n.depth d) (wrong : ¬keptWire n d q) :
    ∃ t, FalseTerm (selectedStack n q) (targets rows) (truths (selectedStack n q) rows) t := by
  by_contra! all
  apply wrong
  refine ⟨fun i f => ?_,?_,?_⟩
  · by_contra eq
    exact all (.wiring (pinSlot f)) (by simpa only [FalseTerm,wiring_slot_family.1] using
      (show ∃ j, ¬ConstraintWiring.Equations (selectedStack n q) j f from ⟨i,eq⟩))
  · change ∀ (i : Fin (2^n.depth)) (j : Fin 1024), j.val/32 < 22 → j.val%32 < 25 → _
    intro i j hi hj
    by_contra e
    apply all (.wiring 17)
    simp only [FalseTerm,wiring_slot_family.2.1,targets,truths,Claims.map,head]
    refine ⟨i,j,hi,hj,(rhs_disagrees ..).mpr ?_⟩
    rw [head_row_value,embedded_disagrees]
    exact e
  · change ∀ j : Fin 4, digestWord n (Keccak.stack n q) false (innerBytes d) j = _
    intro j
    by_contra e
    apply all (.wiring 18)
    simp only [FalseTerm,wiring_slot_family.2.2.1,targets,truths,Claims.map,digest]
    refine ⟨j,(rhs_disagrees ..).mpr ?_⟩
    rw [digest_row_value,embedded_disagrees]
    exact e

end
end MldsaGkr.Proof.Protocol

