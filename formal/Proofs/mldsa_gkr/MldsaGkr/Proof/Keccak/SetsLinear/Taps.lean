import MldsaGkr.Proof.Keccak.SetsLinear.Absorb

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
theorem read_at (n : Bridge.StatementTree.Shape) (g : Stack (2^n.depth))
    (i : Fin (2^n.depth)) (w : Nat) :
    readWord n g i.val w = position g i w := by
  have h : i.val+2^n.depth*w < 2^n.depth*131072 ↔ w < 131072 := by
    constructor
    · intro lt
      by_contra! he
      exact Nat.not_le.mpr lt ((Nat.mul_le_mul_left _ he).trans (Nat.le_add_left ..))
    · intro hw
      calc
        _ < 2^n.depth*(w+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hw
  delta readWord Keccak.Sets.qk position
  split <;> rename_i t
  · rw [dite_eq_left (h.mp t)]
  · rw [dite_eq_right (mt h.mpr t)]
    rfl


variable (p : Params) (hp : Wide p) (x : View)
include hp

theorem pk_full : Full (Bridge.Sets.pk p x) (p.pkBytes/8)
    (fun j => x (base (variant p hp) 13/64+j)) := by
  have b : base (variant p hp) 13 = pickSet p 2359296 4292608 := by rcases hp with rfl|rfl <;> rfl
  rw [b]
  exact raw_full x _ (by rcases hp with rfl|rfl <;> decide) _ _ (by rcases hp with rfl|rfl <;> decide)

theorem msg_full : Full (Bridge.Sets.message p x) 4
    (fun j => x (base (variant p hp) 14/64+j)) := by
  have b : base (variant p hp) 14 = pickSet p 4060160 6690816 := by rcases hp with rfl|rfl <;> rfl
  rw [b]
  exact raw_full x _ (by rcases hp with rfl|rfl <;> decide) _ _ rfl

theorem ct_full : Full (Bridge.Sets.ct p x) (p.challengeBytes/8)
    (fun j => x (base (variant p hp) 15/64+j)) := by
  have b : base (variant p hp) 15 = pickSet p 1048576 2097152 := by rcases hp with rfl|rfl <;> rfl
  rw [b]
  have c : p.challengeBytes = 8*(p.challengeBytes/8) := by rcases hp with rfl|rfl <;> decide
  have h : 0+p.challengeBytes ≤ p.sigBytes := by rcases hp with rfl|rfl <;> decide
  refine ⟨(Bridge.Sets.lengths p x).2.2.2.2.1.trans c, fun j hj z => ?_⟩
  have e := bytesToBits_extract (Bridge.Sets.sig p x) 0 p.challengeBytes (64*j+z.val)
    (by rw [(Bridge.Sets.lengths p x).2.2.1]; exact h) (by omega)
  simp only [Nat.mul_zero,Nat.zero_add,Bridge.Sets.sig,raw] at e
  rw [Bridge.Sets.ct,Bridge.Sets.sig,raw,e,bytesFromBits_bits _ _ _ (by omega),
    aligned_bit _ _ (by rcases hp with rfl|rfl <;> decide)]

theorem high_full : Full (Bridge.Sets.high p x) (16*p.k)
    (fun j => x (base (variant p hp) 17/64+j)) := by
  have b : base (variant p hp) 17 = pickSet p 2564096 4915200 := by rcases hp with rfl|rfl <;> rfl
  rw [b]
  exact raw_full x _ (by rcases hp with rfl|rfl <;> decide) _ _ (by rcases hp with rfl|rfl <;> decide)

variable (n : StatementTree.Shape) (g : Stack (2^n.depth)) (i : Fin (2^n.depth))

theorem input_at (t : Nat) (l : Fin 25) :
    readWord n g i.val (iw (variant p hp) t l.val) =
      (state p (position g i) t 0)[l.val] := by
  delta iw state
  rw [read_at,params_variant,Vector.getElem_ofFn]
  simp [Nat.add_comm t]

theorem end_at (e : Nat) (l : Fin 25) :
    readWord n g i.val (term (variant p hp) e l.val) =
      (terminal p (position g i) e)[l.val] := by
  delta term terminal
  rw [read_at,params_variant,Vector.getElem_ofFn]
  exact congrArg _ (Nat.add_comm _ _)

theorem end_get (e l : Nat) (h : l < 25) :
    readWord n g i.val (term (variant p hp) e l) =
      (terminal p (position g i) e)[l]! := by
  rw [getElem!_pos (terminal p (position g i) e) l h]
  exact end_at p hp n g i e ⟨l,h⟩

def nativeBlock (t : Nat) (l : Fin 25) :=
  Native.block (· ^^^ ·) (variant p hp) n.val n.depth i t l (readWord n g) Nat.toUInt64

def nativeOutput (t : Nat) (l : Fin 25) :=
  Native.output (· ^^^ ·) (variant p hp) n.val n.depth i t l (readWord n g) Nat.toUInt64

theorem native_wired (t : Nat) (l : Fin 25) :
    nativeOutput p hp n g i t l = Keccak.Sets.wired p hp n g i t l := by
  apply UInt64.toBitVec_inj.mp
  apply Verifier.pinE_embed.injective
  exact (output_embed p hp n.val n.depth i t l (readWord n g)).symm.trans
    (Keccak.Sets.wired_exact p hp n g i t l).symm

end MldsaGkr.Proof.Keccak.SetsLinear
