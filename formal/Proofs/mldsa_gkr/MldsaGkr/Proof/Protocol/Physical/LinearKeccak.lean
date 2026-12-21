import MldsaGkr.Proof.Protocol.LinearKeccak
import MldsaGkr.Proof.Protocol.Physical.LinearWords
import MldsaGkr.Proof.Protocol.Physical.OpenShapes

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open Bridge.Sets (Stack slots streams position)
open Bridge.StatementTree (Shape)
open Verifier.Sets (params)
open Keccak.SetsLinear (readWord embedLane)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

variable (v : Variant)
def headRow (n p : Nat) (i : Fin (2^p)) (j : Fin 2048) : SparseRow E p :=
  let t := (Verifier.Sets.heads v).getD (j.val/32) 0
  if j.val/32 < (Verifier.Sets.heads v).length ∧ j.val%32 < 25 then
    wordRow p i (Verifier.Sets.iw v t (j.val%32)) + blockRow v n p i t (j.val%32)
  else 0

def digestRow (p : Nat) (d : Verifier.Digest) (j : Fin 4) : SparseRow E p :=
  wordRow p 0 (Verifier.Sets.term v (streams (params v)+5) j) + literalRow p d[j].toNat

def laneRow (n p : Nat) (k : KeccakResult) (l : Fin 25) : SparseRow E p :=
  Pi.single none (k.out.getD l 0) + ∑ i ∈ range (2^p), ∑ t ∈ range (slots (params v)),
    kernelTap k.inst (i+2^p*t) • outputRow v n p i t l

variable (P : Params) (hp : Wide P) (n : Shape) (g : Stack (2^n.depth))

def headOK := ∀ i : Fin (2^n.depth), ∀ t ∈ Verifier.Sets.heads v, ∀ l : Fin 25,
    readWord n g i (Verifier.Sets.iw v t l) =
      Keccak.SetsLinear.Native.block (· ^^^ ·) v n.val n.depth i t l (readWord n g) Nat.toUInt64

def digestOK (d : Verifier.Digest) := ∀ j : Fin 4,
  readWord n g 0 (Verifier.Sets.term v (streams (params v)+5) j) = d[j]

theorem head_row_value (i : Fin (2^n.depth)) (h : Nat)
    (hl : h < (Verifier.Sets.heads (variant P hp)).length) (l : Fin 25) (b : 32*h+l.val < 2048) :
    let t := (Verifier.Sets.heads (variant P hp))[h]
    rowValue g (headRow (variant P hp) n.val n.depth i ⟨32*h+l.val,b⟩) =
      embedLane (readWord n g i (Verifier.Sets.iw (variant P hp) t l)) +
      embedLane (Keccak.SetsLinear.Native.block (· ^^^ ·) (variant P hp) n.val n.depth i t l
        (readWord n g) Nat.toUInt64) := by
  simp only [headRow,show (32*h+l.val)/32=h by omega,show (32*h+l.val)%32=l.val by omega,
    ite_eq_left (And.intro hl l.isLt),List.getD_eq_getElem _ 0 hl,map_add,
    physical_word n g _ _ i.isLt,physical_block P hp n g _ _ _ i.isLt]

theorem digest_row_value (d : Verifier.Digest) (j : Fin 4) :
    rowValue g (digestRow v n.depth d j) =
      embedLane (readWord n g 0 (Verifier.Sets.term v (streams (params v)+5) j)) +
      embedLane d[j] := by
  rw [digestRow,map_add,physical_word n g _ _ (Nat.two_pow_pos _)]
  apply congrArg (_ + ·)
  change rowValue _ (Pi.single none _) = _
  have eq (u : E) : rowValue g (Pi.single none u) = u := by simp [rowValue,lhs]
  rw [eq,←Keccak.SetsLinear.embed_lit]
  simp

theorem lane_row_value (k : KeccakResult) (l : Fin 25) :
    rowValue g (laneRow (variant P hp) n.val n.depth k l) =
      k.out.getD l 0 + Keccak.SetsLinear.laneValue P hp n g k.inst l := by
  rw [laneRow,map_add,map_sum,Keccak.SetsLinear.laneValue,params_variant]
  have con (u : E) : rowValue g (Pi.single none u) = u := by simp [rowValue,lhs]
  rw [con]
  apply congrArg (k.out.getD l 0 + ·)
  apply sum_congr rfl
  intro i hi
  rw [map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul,physical_output P hp n g _ _ _ (mem_range.mp hi),
    ←Keccak.SetsLinear.split_output,Keccak.SetsLinear.output_embed]
  rfl

theorem rhs_disagrees {p} (g : Stack (2^p)) (q : SparseRow E p) : q none ≠ lhs g q ↔ rowValue g q ≠ 0 :=
  not_congr add_eq_zero_iff_E.symm

theorem embedded_zero (a b : UInt64) : embedLane a + embedLane b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_E]
  exact pinE_embed.injective.eq_iff.trans UInt64.toBitVec_inj

theorem wire_truth (d : Verifier.Digest)
    (heads : ∀ i j, rowValue g (headRow (variant P hp) n.val n.depth i j) = 0)
    (digest : ∀ j, rowValue g (digestRow (variant P hp) n.depth d j) = 0) :
    headOK (variant P hp) n g ∧ digestOK (variant P hp) n g d := by
  constructor
  · intro i t ht l
    obtain ⟨h,hl,rfl⟩ := List.mem_iff_getElem.mp ht
    have lim : (Verifier.Sets.heads (variant P hp)).length ≤ 64 := by rcases hp with rfl|rfl <;> decide +kernel
    have b : 32*h+l.val < 2048 := by omega
    exact (embedded_zero ..).mp ((head_row_value P hp n g i h hl l b).symm.trans (heads ..))
  · intro j
    exact (embedded_zero ..).mp ((digest_row_value (variant P hp) n g d j).symm.trans (digest j))

end
end MldsaGkr.Proof.Protocol.Physical
