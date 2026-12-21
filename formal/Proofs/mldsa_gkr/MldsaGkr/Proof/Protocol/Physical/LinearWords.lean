import MldsaGkr.Proof.Keccak.SetsLinear.Taps
import MldsaGkr.Proof.Protocol.LinearWords
import MldsaGkr.Proof.Protocol.Physical.LinearEval

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open Bridge.Sets (Stack position)
open Keccak.SetsLinear (readWord)
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def wordRow (p i w : Nat) : SparseRow E p :=
  if h : i < 2^p then packedWordRow ⟨i,h⟩ w else 0

def literalRow (p c : Nat) : SparseRow E p := Pi.single none (eOfNat c)
variable (v : Variant)

def blockRow (n p i t l : Nat) := Keccak.SetsLinear.Native.block (·+·) v n p i t l (wordRow p) (literalRow p)
def outputRow (n p i t l : Nat) := Keccak.SetsLinear.Native.output (·+·) v n p i t l (wordRow p) (literalRow p)

theorem map_block {p} (M : SparseRow E p →ₗ[E] E) (n i t l : Nat) :
    M (blockRow v n p i t l) = Keccak.SetsLinear.Native.block (·+·) v n p i t l (fun j w => M (wordRow p j w))
      (fun c => M (literalRow p c)) := by
  exact Keccak.SetsLinear.map_block _ _ M (map_zero M) (map_add M) v n p i t l _ _

theorem map_output {p} (M : SparseRow E p →ₗ[E] E) (n i t l : Nat) :
    M (outputRow v n p i t l) = Keccak.SetsLinear.Native.output (·+·) v n p i t l (fun j w => M (wordRow p j w))
      (fun c => M (literalRow p c)) := by
  exact Keccak.SetsLinear.map_output _ _ M (map_zero M) (map_add M) v n p i t l _ _

theorem side_word {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 17) (rhs : Bool) (j w : Nat) :
    evalSide rhs x (wordRow p j w) = if rhs then 0 else wordKernel z * kernelTap y j * kernelTap wd w := by
  by_cases h : j < 2^p
  · rw [wordRow,dite_eq_left h]
    exact eval_word x z y wd split hz hy hw rhs ⟨j,h⟩ w
  · simp [wordRow,h,kernelTap_eq,hy]

theorem physical_word (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth)) (i w : Nat) (hi : i < 2^n.depth) :
    rowValue g (wordRow n.depth i w) = Keccak.SetsLinear.embedLane (readWord n g i w) := by
  rw [wordRow,dite_eq_left hi,word_value,Keccak.SetsLinear.read_at n g ⟨i,hi⟩]

private theorem bounded_block {n p i} (hi : i < 2^p) (hn : 1 < 2^p) (t l : Nat)
    (a b : Nat → Nat → E) (c : Nat → E) (same : ∀ j, j<2^p → a j = b j) :
    Keccak.SetsLinear.Native.block (·+·) v n p i t l a c = Keccak.SetsLinear.Native.block (·+·) v n p i t l b c := by
  simp only [Keccak.SetsLinear.Native.block,same i hi,same 1 hn,same _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

private theorem bounded_output {n p i} (hi : i < 2^p) (hn : 1 < 2^p) (t l : Nat)
    (a b : Nat → Nat → E) (c : Nat → E) (same : ∀ j, j<2^p → a j = b j) :
    Keccak.SetsLinear.Native.output (·+·) v n p i t l a c = Keccak.SetsLinear.Native.output (·+·) v n p i t l b c := by
  simp only [Keccak.SetsLinear.Native.output,same i hi,bounded_block v hi hn _ _ _ _ _ same]

private theorem lit_value {p} (g : Stack (2^p)) (c : Nat) : rowValue g (literalRow p c) = eOfNat c := by
  simp [rowValue,literalRow,lhs]

variable (P : Params) (hp : Wide P)

theorem physical_block (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth)) (i t l : Nat) (hi : i < 2^n.depth) :
    rowValue g (blockRow (variant P hp) n.val n.depth i t l) =
      Keccak.SetsLinear.embedLane (Keccak.SetsLinear.Native.block (· ^^^ ·) (variant P hp) n.val n.depth i t l
        (readWord n g) Nat.toUInt64) := by
  rw [map_block,←Keccak.SetsLinear.block_embed]
  simp only [lit_value]
  apply bounded_block _ hi (by rw [n.pow_depth]; exact lt_of_lt_of_le (by decide : 1<16) (Nat.le_max_left ..))
  intro j hj
  exact funext fun w => physical_word n g j w hj

theorem physical_output (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth)) (i t l : Nat) (hi : i < 2^n.depth) :
    rowValue g (outputRow (variant P hp) n.val n.depth i t l) =
      Keccak.SetsLinear.embedLane (Keccak.SetsLinear.Native.output (· ^^^ ·) (variant P hp) n.val n.depth i t l
        (readWord n g) Nat.toUInt64) := by
  rw [map_output,←Keccak.SetsLinear.output_embed,Keccak.SetsLinear.program_output]
  simp only [lit_value]
  apply bounded_output _ hi (by rw [n.pow_depth]; exact lt_of_lt_of_le (by decide : 1<16) (Nat.le_max_left ..))
  intro j hj
  exact funext fun w => physical_word n g j w hj

end
end MldsaGkr.Proof.Protocol.Physical
