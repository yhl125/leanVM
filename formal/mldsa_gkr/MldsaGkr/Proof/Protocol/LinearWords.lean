import MldsaGkr.Proof.Protocol.LinearEval
import MldsaGkr.Proof.Keccak
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Bridge MldsaGkr.Reduction LinearConsistency KeccakGkr
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def wordRow (p i w : Nat) : SparseRow E p :=
  if h : i < 2^p then packedWordRow ⟨i,h⟩ w else 0

def literalRow (p c : Nat) : SparseRow E p := Pi.single none (eOfNat c)
def blockRow (n p i t l : Nat) := Native.block (·+·) n p i t l (wordRow p) (literalRow p)
def outputRow (n p i t l : Nat) := Native.output (·+·) n p i t l (wordRow p) (literalRow p)

theorem map_block {p} (M : SparseRow E p →ₗ[E] E) (n i t l : Nat) :
    M (blockRow n p i t l) = Native.block (·+·) n p i t l (fun j w => M (wordRow p j w))
      (fun c => M (literalRow p c)) := by
  simp only [blockRow,Native.block,apply_ite M,map_add,map_zero]

theorem map_output {p} (M : SparseRow E p →ₗ[E] E) (n i t l : Nat) :
    M (outputRow n p i t l) = Native.output (·+·) n p i t l (fun j w => M (wordRow p j w))
      (fun c => M (literalRow p c)) := by
  unfold outputRow Native.output
  dsimp only [Id.run]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split_ifs
  · simp; rfl
  · exact (map_add ..).trans (congrArg (M (wordRow p i _) + ·) (map_block ..))

theorem side_word {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (rhs : Bool) (j w : Nat) :
    evalSide rhs x (wordRow p j w) = if rhs then 0 else wordKernel z * kernelTap y j * kernelTap wd w := by
  by_cases h : j < 2^p
  · rw [wordRow,dite_eq_left h]
    exact eval_word x z y wd split hz hy hw rhs ⟨j,h⟩ w
  · simp [wordRow,h,kernelTap_eq,hy]

theorem physical_word (n : Verifier.Subject) (q : Keccak.Candidate n) (i w : Nat) (hi : i < 2^n.depth) :
    rowValue (selectedStack n q) (wordRow n.depth i w) =
      Keccak.embedLane (PhysicalKeccak.readWord n (Keccak.stack n q) i w) := by
  rw [wordRow,dite_eq_left hi,word_value]
  by_cases hw : w < 65536
  · have bound : i+2^n.depth*w < n.size*65536 := by
      rw [←n.pow_depth]
      calc
        _ < 2^n.depth*(w+1) := by rw [Nat.mul_succ]; lia
        _ ≤ _ := Nat.mul_le_mul_left _ hw
    simp only [MatrixRows.localWord,hw,dite_true,PhysicalKeccak.readWord,PhysicalKeccak.stack,
      StatementHeap.stackWord,bound]
    rfl
  · have bound : ¬i+2^n.depth*w < n.size*65536 := by
      rw [←n.pow_depth]
      have := Nat.mul_le_mul_left (2^n.depth) (Nat.le_of_not_gt hw)
      lia
    simp only [MatrixRows.localWord,hw,dite_false,PhysicalKeccak.readWord,PhysicalKeccak.stack,
      StatementHeap.stackWord,bound]
    rfl

private theorem bounded_block {n p i} (hi : i < 2^p) (hn : 1 < 2^p) (t l : Nat)
    (a b : Nat → Nat → E) (c : Nat → E) (same : ∀ j, j<2^p → a j = b j) :
    Native.block (·+·) n p i t l a c = Native.block (·+·) n p i t l b c := by
  simp only [Native.block,same i hi,same 1 hn,same _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

private theorem bounded_output {n p i} (hi : i < 2^p) (hn : 1 < 2^p) (t l : Nat)
    (a b : Nat → Nat → E) (c : Nat → E) (same : ∀ j, j<2^p → a j = b j) :
    Native.output (·+·) n p i t l a c = Native.output (·+·) n p i t l b c := by
  simp only [Native.output,same i hi,bounded_block hi hn _ _ _ _ _ same]

private theorem lit_value {p} (g : Records.Stack (2^p)) (c : Nat) : rowValue g (literalRow p c) = eOfNat c := by
  simp [rowValue,literalRow,lhs]

theorem physical_block (n : Verifier.Subject) (q : Keccak.Candidate n) (i t l : Nat) (hi : i < 2^n.depth) :
    rowValue (selectedStack n q) (blockRow n.val n.depth i t l) =
      Keccak.embedLane (Native.block (· ^^^ ·) n.val n.depth i t l
        (PhysicalKeccak.readWord n (Keccak.stack n q)) Nat.toUInt64) := by
  rw [map_block,←Keccak.block_embed]
  simp only [lit_value]
  apply bounded_block hi (by rw [n.pow_depth]; exact lt_of_lt_of_le (by decide : 1<16) (Nat.le_max_left ..))
  intro j hj
  exact funext fun w => physical_word n q j w hj

theorem physical_output (n : Verifier.Subject) (q : Keccak.Candidate n) (i t l : Nat) (hi : i < 2^n.depth) :
    rowValue (selectedStack n q) (outputRow n.val n.depth i t l) =
      Keccak.embedLane (Native.output (· ^^^ ·) n.val n.depth i t l
        (PhysicalKeccak.readWord n (Keccak.stack n q)) Nat.toUInt64) := by
  rw [map_output,←Keccak.output_embed,Keccak.program_output]
  simp only [lit_value]
  apply bounded_output hi (by rw [n.pow_depth]; exact lt_of_lt_of_le (by decide : 1<16) (Nat.le_max_left ..))
  intro j hj
  exact funext fun w => physical_word n q j w hj

end
end MldsaGkr.Proof.Protocol

