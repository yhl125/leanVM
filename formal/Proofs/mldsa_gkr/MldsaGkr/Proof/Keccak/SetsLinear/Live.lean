import MldsaGkr.Proof.Keccak.SetsLinear.Leaf
import MldsaGkr.Proof.Keccak.SetsLinear.Heap
import MldsaGkr.Proof.Keccak.SetsLinear.Links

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


open Reduction.Sets (Block Links dest)
open Verifier.Sets (heads starts)
open LeanVM.Protocol.KeccakGkr (ZeroOn)
open Bridge.Sets (routes)
set_option maxHeartbeats 1200000

theorem hash_words (h : Heads p hp n g) (zero : TableZero p hp n g)
    (pins : Reduction.Sets.LinearBits p (position g i)) :
    Reduction.Sets.HashWords p (position g i) := by
  obtain ⟨tr,mu,c,ball,_,_⟩ := serial_order p hp
  refine ⟨matrix_links p hp n g i h zero,?_,?_,?_,?_⟩
  · have e := serial_links p hp n g i h zero _ _ _ tr
      (shakeBlock 136 (Bridge.Sets.pk p (position g i)))
      (by intro b hb l; rw [Nat.zero_add]; exact tr_block p hp n g i b hb l)
    simpa only [Nat.zero_add,Nat.add_zero,ite_eq_right (by decide : (0:Nat) ≠ 2)] using e
  · exact serial_links p hp n g i h zero _ _ _ mu _ (by
      intro b hb l
      have : b=0 := by omega
      subst b
      exact tr_mu p hp n g i pins l)
  · exact serial_links p hp n g i h zero _ _ _ c _ (challenge_block p hp n g i)
  · exact serial_links p hp n g i h zero _ _ _ ball _ (ball_block p hp n g i)

theorem tree_words (cap : 17+n.depth ≤ 40) (h : Heads p hp n g) (zero : TableZero p hp n g)
    (d : Verifier.Digest)
    (digest : ∀ j : Fin 4, readWord n g 0 (term (variant p hp) (streams p+5) j) = d[j]) :
    Reduction.Sets.TreeWords p n.val g (Verifier.innerBytes d) := by
  obtain ⟨_,_,_,_,leaf,heap⟩ := serial_order p hp
  refine ⟨fun u => ?_,fun u => ?_,fun j => ?_⟩
  · exact serial_links p hp n g u h zero _ _ _ leaf _ (leaf_block p hp n g u)
  · exact serial_links p hp n g u h zero _ _ _ heap _ (by
      intro b hb l
      have : b=0 := by omega
      subst b
      exact heap_block p hp n g u cap l)
  · exact (end_get p hp n g ⟨0,Nat.two_pow_pos _⟩ (streams p+5) j.val (j.isLt.trans (by decide))).symm.trans
      ((digest j).trans (digest_lane d j).symm)

end MldsaGkr.Proof.Keccak.SetsLinear
