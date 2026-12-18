import MldsaGkr.Contraction.Ports
import MldsaGkr.Verifier.Data

namespace MldsaGkr.Contraction
open MldsaGkr.Verifier

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def slotBin (s : Nat) := 2^(s / 128) - 1 + s % 128 / 2^(7 - s / 128)

theorem slot_order : Data.slotOrder = (List.range 1024).map slotBin := by decide +kernel

def chunks : List (List Nat) :=
  (List.range 43).map fun i => (List.range (min 6 (255-6*i))).map (6*i + ·)

theorem six_bit_cover : chunks.flatten = List.range 255 := by decide +kernel

variable {E : Type}
section
variable [Zero E] [One E] [Add E] [Mul E]

def slots (a : Table E) := Data.slotOrder.zipIdx.map fun t => (t.1, a t.2)

def bitTerm (bins : Table E) (mask i : Nat) := if mask.testBit i then bins i else 0

def sixBit (bins : Table E) (mask : Nat) :=
  (chunks.map fun block => (block.map (bitTerm bins mask)).sum).sum

def masks (coeff : Nat → E) : List (Block E) :=
  (1, Data.fixed) :: Data.selectionColumns.map fun c => (coeff c.1, c.2)

def selectionRef (u : List E) :=
  let bins := read (scatter 256 (slots (live 1024 u)))
  masks (fun mask => ((List.range 256).map (bitTerm bins mask)).sum)

def selectionGen (u : List E) :=
  let bins := collect (slots (splitLive 1024 u))
  masks (sixBit bins)

end

variable [Field E]

theorem six_bit_sum (bins : Table E) (mask : Nat) :
    sixBit bins mask = ((List.range 255).map (bitTerm bins mask)).sum := by
  rw [← six_bit_cover, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

theorem mask_identity (u : List E) : selectionGen u = selectionRef u := by
  unfold selectionGen selectionRef
  rw [live_prefix]
  refine congrArg masks (funext fun mask => ?_)
  rw [six_bit_sum]
  conv_rhs => rw [List.sum_range_succ _ 255]
  have last : collect (slots (live 1024 u)) 255 = 0 := by
    have cert : Data.slotOrder.all (· < 255) = true := by decide +kernel
    have bound (t : Nat × Nat) (ht : t ∈ Data.slotOrder.zipIdx) : 255 ≠ t.1 := by
      have hm : t.1 ∈ Data.slotOrder := List.fst_mem_of_mem_zipIdx ht
      have := of_decide_eq_true (List.all_eq_true.mp cert _ hm)
      omega
    unfold collect slots
    rw [List.map_map]
    have eq : ∀ t ∈ Data.slotOrder.zipIdx,
        (if 255 = t.1 then live 1024 u t.2 else 0) = 0 :=
      fun t ht => ite_eq_right (bound t ht)
    simpa [Function.comp_def] using congrArg List.sum (List.map_congr_left eq)
  simp only [bitTerm, scatter_read, show 255 < 256 by decide, last,
    ite_self, add_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have lt : i < 256 := Nat.lt_succ_of_lt (List.mem_range.mp hi)
  rw [bitTerm, bitTerm, scatter_read, ite_eq_left lt]

theorem selector_identity (a : Table E) (u right : List E) :
    contracted a (splitLive 227 right) (selectionGen u) =
    dot 227 (read (scatter 227 (signals a (selectionRef u)))) (live 227 right) := by
  rw [mask_identity, live_prefix, transpose_dot]
  intro j hj
  simp [live, Nat.not_lt.mpr hj]

end MldsaGkr.Contraction
