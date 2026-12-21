import MldsaGkr.Proof.Protocol.Physical.LinearPorts
import MldsaGkr.Proof.Protocol.Physical.LinearBytes

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets (params tableData columnOffset portForm publicBit base iw term)
open Rows Rows.Parametric
open Profiles (Variant layout)
open Bridge.Sets (View Stack bitAt position slots streams ballStart)
open Reduction.FixedProjection (bitE)
open MldsaGkr.Reduction.RowConstraints (Wire Form)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Linear
noncomputable section

variable (v : Variant)
set_option maxRecDepth 65536

namespace LocalWiring
open Bridge.Sets (xa sc sj sb zd rd hd he digit responsePort)
variable (x : View)
set_option maxHeartbeats 3500000

theorem wires_at (c : Nat → Bool) (o w b : Nat) (hb : b < w) :
    (wires c o w)[b]! = c (o+b) := by
  rw [getElem!_pos _ _ (by simpa [wires] using hb)]
  simp [wires]

theorem bits_at (n w b : Nat) (hb : b < w) : (bits n w)[b]! = n.testBit b := by
  rw [getElem!_pos _ _ (by simpa [bits] using hb)]
  simp [bits]

theorem value_bit (bs : List Bool) (i : Nat) : (value bs).testBit i = bs[i]! := by
  induction bs generalizing i with
  | nil => simp [value, getElem!_neg]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [value, Nat.testBit_zero]
    | succ i =>
      rw [value, Nat.testBit_succ]
      have half : (b.toNat + 2 * value bs) / 2 = value bs := by
        cases b
        · simp
        · simp; lia
      simpa [half] using ih i

private theorem column_zd (r : Nat) : Row.column v x .zd r = zd (params v) x r := by
  funext b
  delta Row.column columnOffset
  simp only [show (tableData v .zd).views = 0 by cases v <;> rfl,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  cases v <;> rfl

private theorem column_rd (r : Nat) : Row.column v x .rd r = rd (params v) x r := by
  funext b
  delta Row.column columnOffset
  simp only [show (tableData v .rd).views = 0 by cases v <;> rfl,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  cases v <;> rfl

private theorem column_sc (r : Nat) : Row.column v x .sc r = sc (params v) x r := by
  funext b
  delta Row.column columnOffset
  simp only [show (tableData v .sc).views = 0 by cases v <;> rfl,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  cases v <;> rfl

private theorem column_sj (r : Nat) : Row.column v x .sj r = sj (params v) x r := by
  funext b
  delta Row.column columnOffset
  simp only [show (tableData v .sj).views = 0 by cases v <;> rfl,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  cases v <;> rfl

private theorem column_he  : Row.column v x .he 0 = he (params v) x  := by
  funext b
  delta Row.column columnOffset
  simp only [show (tableData v .he).views = 0 by cases v <;> rfl,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  cases v <;> rfl

private theorem column_xa (s u : Nat) : Row.column v x .xa (512*s+u) = xa (params v) x s u := by
  funext b
  delta Row.column columnOffset
  simp only [show (tableData v .xa).views = 0 by cases v <;> rfl,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  cases v <;> rfl

theorem zd_f (r : Nat) :
    printed v x .zd r "f" = wires (zd (params v) x r) 0 20 := by
  simp only [printed,column_zd]
  generalize zd (params v) x r = c
  cases v <;> kernel_rfl

theorem rd_r (r : Nat) :
    printed v x .rd r "r" = wires (rd (params v) x r) 0 23 := by
  simp only [printed,column_rd]
  generalize rd (params v) x r = c
  cases v <;> kernel_rfl

theorem xa_v (s u : Nat) :
    printed v x .xa (512*s+u) "v" = wires (xa (params v) x s u) 0 23 := by
  simp only [printed,column_xa]
  generalize xa (params v) x s u = c
  cases v <;> kernel_rfl

theorem xa_ord (s u : Nat) :
    printed v x .xa (512*s+u) "ord" = wires (xa (params v) x s u) 23 9 := by
  simp only [printed,column_xa]
  generalize xa (params v) x s u = c
  cases v <;> kernel_rfl

theorem sc_y (r : Nat) :
    printed v x .sc r "y" = wires (sc (params v) x r) 0 8 := by
  simp only [printed,column_sc]
  generalize sc (params v) x r = c
  cases v <;> kernel_rfl

theorem sc_n (r : Nat) :
    printed v x .sc r "n" = wires (sc (params v) x r) 8 6 := by
  simp only [printed,column_sc]
  generalize sc (params v) x r = c
  cases v <;> kernel_rfl

theorem he_e  :
    printed v x .he 0 "e" = wires (he (params v) x) 0 (8*(params v).k) := by
  simp only [printed,column_he]
  generalize he (params v) x  = c
  cases v <;> kernel_rfl

theorem sj_s (r : Nat) :
    printed v x .sj r "s" = [sj (params v) x r 8] := by
  simp only [printed,column_sj]
  cases v <;> kernel_rfl

theorem hd_y (i : Fin 128) :
    printed v x .hd i.val "y" = wires (hd (params v) x i) 0 8 := by
  simp only [printed,Row.hd_column]
  generalize hd (params v) x i = c, he (params v) x = d, publicBit v .hd i.val = u
  cases v <;> kernel_rfl

theorem hd_py (i : Fin 128) :
    printed v x .hd i.val "py" = wires (hd (params v) x i) 8 8 := by
  simp only [printed,Row.hd_column]
  generalize hd (params v) x i = c, he (params v) x = d, publicBit v .hd i.val = u
  cases v <;> kernel_rfl

theorem sb_cur (r : Nat) (k : Fin 256) :
    printed v x .sb (256*r+k.val) "cur" = [sb (params v) x r k 0, sb (params v) x r k 1] := by
  simp only [printed,Row.sb_column]
  generalize sb (params v) x r k = c, sj (params v) x r = d, publicBit v .sb (256*r+k.val) = u
  cases v <;> kernel_rfl


theorem rd_digit (r j b : Nat) : (printed v x .rd (256*r+j) "digit")[b]! =
    (digit (params v) x r j).testBit b := by
  delta Bridge.Sets.digit
  simp only [value_bit]
  simp only [printed,column_rd]
  rfl

theorem zd_zc (r j : Nat) : printed v x .zd (256*r+j) "zc" = responsePort (params v) x r j := by
  simp only [printed,column_zd]
  rfl

theorem xa_nxt (s u : Nat) :
    printed v x .xa (512*s+u) "nxt" =
      let c := xa (params v) x s u
      port "nxt" ((MatrixAccept c).read c 32).2 := by
  simp only [printed,column_xa]
  rfl

theorem sc_nxt (u : Nat) :
    printed v x .sc u "nxt" =
      let c := sc (params v) x u
      port "nxt" ((Rows.Parametric.challenge (params v) c).read c 14).2 := by
  simp only [printed,column_sc]
  rfl

theorem sb_nxt (r : Nat) (k : Fin 256) :
    let p := params v
    let cs := printed v x .sb (256*r+k.val) "nxt"
    (cs[0]!,cs[1]!) = Rows.Parametric.next p r (sj p x r) k (sb p x r k) := by
  simp only [printed,Row.sb_column,Row.sb_public]
  rfl

end LocalWiring
end
end MldsaGkr.Proof.Protocol.Physical
