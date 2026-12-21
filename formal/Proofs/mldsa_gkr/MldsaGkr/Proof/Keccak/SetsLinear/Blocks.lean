import MldsaGkr.Proof.Keccak.SetsLinear.Short
import MldsaGkr.Proof.Keccak.SetsLinear.Taps

namespace MldsaGkr.Proof.Keccak.SetsLinear
open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open MldsaGkr.Bridge
open Bridge.Sets (View raw bitAt position Stack slots streams)
open Bridge.SignatureHash (bit padded fold_bits padded_bit padded_size read_append bits_append firstBytes
  firstBytes_size firstBytes_bits slot)
open Reduction.Sets (shakeBlock zeroState)
open Rows.Parametric (Wide)
open Profiles (Variant)
open Proof.Sets (variant params_variant)

set_option maxRecDepth 16384

open Bridge.Sets (pickSet trCount chCount ballStart leafStart nodeStart terminal state out)
open Verifier.Sets (params base term iw)

variable (p : Params) (hp : Wide p) (n : StatementTree.Shape) (g : Stack (2^n.depth)) (i : Fin (2^n.depth))

theorem slot_hi (j : Nat) : ¬ slot j%8 < 6 := by delta slot; omega
theorem slot_eq (j : Nat) : 2*(slot j/8)+slot j%2 = j := by delta slot; omega

theorem id_return {α} (a : α) : (pure a : Id α) = a := rfl
set_option maxHeartbeats 1000000

theorem matrix_block (r : Fin p.k) (j : Fin p.l) (b : Nat) (hb : b < 6) (l : Fin 25) :
    nativeBlock p hp n g i (8*Bridge.Sets.stream p r j+b) l =
      Reduction.Sets.squeezeBlock 168 (Bridge.Sets.seed p (position g i) r j) b l := by
  let a := Bridge.Sets.stream p r j
  have e : a%p.l = j.val ∧ a/p.l = r.val := by
    dsimp only [a,Bridge.Sets.stream]
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    exact ⟨rfl,rfl⟩
  dsimp only [a] at e
  have off : base (variant p hp) (13+0) = pickSet p 2359296 4292608 := by rcases hp with rfl|rfl <;> rfl
  obtain ⟨_,_,d,m⟩ := (Bridge.Sets.routes hp).1 _ (Bridge.Sets.stream_lt p r j) b hb
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,m,hb,ite_true,d,off,
    Reduction.Sets.squeezeBlock,read_at,e.1,e.2]
  by_cases h : b = 0
  · simp only [h,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,seed_block p hp]
  · simp [h]

theorem tr_block (b : Nat) (hb : b < trCount p) (l : Fin 25) :
    nativeBlock p hp n g i (slot b) l = shakeBlock 136 (Bridge.Sets.pk p (position g i)) b l := by
  have h : b ≤ p.pkBytes/8/17 := by
    have h : trCount p = p.pkBytes/8/17+1 := by rcases hp with rfl|rfl <;> decide
    omega
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,hb,ite_true,
    read_at,full_block (pk_full p hp _) b h,padWord,Nat.mul_comm b 17]
  split <;> rename_i hl
  · rw [ite_eq_right (by omega : ¬l.val < 17)]
  · rw [ite_eq_left (by omega : l.val < 17)]

theorem tr_mu (pins : Reduction.Sets.LinearBits p (position g i)) (l : Fin 25) :
    nativeBlock p hp n g i (slot (trCount p)) l =
      shakeBlock 136 (Bridge.Sets.tr p (position g i) ++ Bridge.Sets.muTail p (position g i)) 0 l := by
  have off : base (variant p hp) (13+3) = pickSet p 3211776 5559808 := by rcases hp with rfl|rfl <;> rfl
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,
    lt_self_iff_false,ite_true,off,mu_block p hp _ pins]
  by_cases h : l.val < 8
  · rw [ite_eq_right (by omega : ¬l.val ≥ 17),ite_eq_left h,ite_eq_left h,end_get p hp n g i _ _ l.isLt]
  · simp only [read_at,h,ite_false]
    split_ifs <;> first | rfl | omega

theorem challenge_block (b : Nat) (hb : b < chCount p) (l : Fin 25) :
    nativeBlock p hp n g i (slot (trCount p+1+b)) l =
      shakeBlock 136 (Bridge.Sets.mu p (position g i) ++ Bridge.Sets.high p (position g i)) b l := by
  have h : b ≤ (8+16*p.k)/17 := by
    have e : chCount p = (8+16*p.k)/17+1 := by rcases hp with rfl|rfl <;> decide
    omega
  have hi : trCount p+1+b < ballStart p := Nat.add_lt_add_left hb _
  have full := (first_full (terminal p (position g i) (streams p+1))).append (high_full p hp (position g i))
  unfold Bridge.Sets.mu
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,
    show ¬trCount p+1+b < trCount p by omega,show trCount p+1+b ≠ trCount p by omega,hi,
    ite_true,Nat.add_sub_cancel_left,full_block full b h]
  by_cases hl : l.val < 17
  · rw [ite_eq_right (by omega : ¬l.val ≥ 17),ite_eq_left hl]
    by_cases m : 17*b+l.val < 8
    · have last : ¬(b = (8+16*p.k)/17 ∧ l.val=16) := by omega
      simp only [m,ite_true,show 17*b+l.val < 8+16*p.k by omega, padWord,last,ite_false,
        show 17*b+l.val ≠ 8+16*p.k by omega,end_get p hp n g i _ _ (by omega : 17*b+l.val < 25)]
      simp
    · simp only [m,ite_false,read_at,padWord,Nat.mul_comm b 17]
  · rw [ite_eq_left (by omega : l.val ≥ 17),ite_eq_right hl]

theorem ball_block (b : Nat) (hb : b < 2) (l : Fin 25) :
    nativeBlock p hp n g i (slot (ballStart p+b)) l =
      Reduction.Sets.squeezeBlock 136 (Bridge.Sets.ct p (position g i)) b l := by
  have lo : trCount p < ballStart p+b := by delta ballStart; omega
  have nxt : ballStart p+b < leafStart p := Nat.add_lt_add_left hb _
  simp only [nativeBlock,Native.block,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,
    Nat.not_lt.mpr lo.le,ne_of_gt lo,Nat.not_lt.mpr (Nat.le_add_right (ballStart p) b),
    nxt,ite_true,Reduction.Sets.squeezeBlock]
  by_cases m : b = 0
  · simp only [m, Nat.add_zero,ite_true,full_block (ct_full p hp _) 0 (Nat.zero_le _),padWord,
      Nat.mul_zero,Nat.zero_mul,Nat.zero_add,read_at]
    split <;> rename_i hl
    · rw [ite_eq_right (by omega : ¬l.val < 17)]
    · rw [ite_eq_left (by omega : l.val < 17)]
  · simp [m]

end MldsaGkr.Proof.Keccak.SetsLinear
