import MldsaGkr.Bridge.Sets.Statement
import MldsaGkr.Bridge.StatementHeap.Block
import MldsaGkr.Reduction.Sets.Rows
import LeanVM.Protocol.Keccak.Inj

namespace MldsaGkr.Reduction.Sets
open MLDSA.Spec Bridge.Sets
open Bridge.SignatureHash (slot firstBytes)
open Bridge.StatementTree (Digest Wire)
open Bridge.StatementHeap (packLE byte_pack)
open LeanVM.Protocol.KeccakGkr (roundsFrom keccakF1600_injective)
open Rows.Parametric (Wide)

variable (p : Params) (v : View)

-- Second-half outputs at unused slots are compared with the full public image of zero.
structure Halves : Prop where
  first : ∀ t < slots p, ∀ l : Fin 25,
    (state p v t 1)[l.val] = (roundsFrom 0 12 (state p v t 0))[l.val]
  unused : ∀ t < slots p, ¬liveSlot p t → ∀ l : Fin 25,
    (out p v t)[l.val] = (LeanVM.Semantics.keccakF1600 (Vector.replicate 25 0))[l.val]

private theorem permute (a : KeccakState) : keccakF1600 a = LeanVM.Semantics.keccakF1600 a := by
  rw [← joined]
  unfold roundsFrom
  rw [← List.foldl_append]
  rfl

theorem rounds (h : Halves p v) : Rounds p v := by
  have eq (t : Nat) (ht : t < slots p) : state p v t 1 = roundsFrom 0 12 (state p v t 0) :=
    Vector.ext fun l hl => h.first t ht ⟨l,hl⟩
  refine ⟨eq,?_⟩
  intro t ht off
  apply keccakF1600_injective
  rw [← permute,← joined,← eq t ht]
  exact Vector.ext fun l hl => h.unused t ht off ⟨l,hl⟩

abbrev Block := Nat → Fin 25 → UInt64
abbrev zeroState : KeccakState := Vector.replicate 25 0

def shakeBlock (rate : Nat) (m : Bytes) : Block :=
  fun b l => (shakeMix rate (BytesToBits m) zeroState b)[l.val]

def treeBlock (wire : Wire) : Block :=
  fun b l => if l.val < 17 then Bridge.StatementLeaf.rateWord (Bridge.StatementLeaf.pad wire) b l.val else 0

-- Position-local head, output-to-next XORs and final output, lane by lane.
structure Links (route : Nat → Nat) (count : Nat) (block : Block) (dest : KeccakState) : Prop where
  head : ∀ l : Fin 25, (state p v (route 0) 0)[l.val] = block 0 l
  next : ∀ b, b+1 < count → ∀ l : Fin 25,
    (out p v (route b))[l.val] = (state p v (route (b+1)) 0)[l.val] ^^^ block (b+1) l
  last : ∀ l : Fin 25, (out p v (route (count-1)))[l.val] = dest[l.val]

def squeezeBlock (rate : Nat) (m : Bytes) : Block :=
  fun b l => if b = 0 then shakeBlock rate m 0 l else 0

def dest : KeccakState := Vector.ofFn fun l =>
  if 8*l.val < p.challengeBytes then packLE (fun b => (ct p v)[8*l.val+b]!)
  else (terminal p v (streams p+2))[l.val]

structure HashWords : Prop where
  matrix : ∀ (r : Fin p.k) (j : Fin p.l), let s := stream p r j
    Links p v (fun b => 8*s+b) 6 (squeezeBlock 168 (seed p v r j)) (terminal p v s)
  tr : Links p v slot (trCount p) (shakeBlock 136 (pk p v)) (terminal p v (streams p))
  mu : Links p v (fun b => slot (trCount p+b)) 1
    (shakeBlock 136 (Bridge.Sets.tr p v ++ muTail p v)) (terminal p v (streams p+1))
  hash : Links p v (fun b => slot (trCount p+1+b)) (chCount p)
    (shakeBlock 136 (Bridge.Sets.mu p v ++ high p v)) (dest p v)
  ball : Links p v (fun b => slot (ballStart p+b)) 2 (squeezeBlock 136 (ct p v))
    (terminal p v (streams p+3))

variable (n : Nat) (g : Stack (2^depth n)) (d : Digest)

structure TreeWords : Prop where
  leaves : ∀ i, Links p (position g i) (fun b => slot (leafStart p+b)) (leafCount p)
    (treeBlock (Bridge.Sets.leaves p n (rowsOf p n g) i.val)) (terminal p (position g i) (streams p+4))
  heap : ∀ i, Links p (position g i) (fun b => slot (nodeStart p+b)) 1
    (treeBlock (heapWire p n g i.val)) (terminal p (position g i) (streams p+5))
  digest : ∀ j : Fin 4, (terminal p (position g ⟨0,Nat.two_pow_pos _⟩) (streams p+5))[j.val]! =
    packLE (fun k => d[8*j.val+k]!)

private theorem shake_xor (m : Bytes) (a : KeccakState) (b : Nat) (l : Fin 25) :
    (shakeMix 136 (BytesToBits m) a b)[l.val] = a[l.val] ^^^ shakeBlock 136 m b l := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  change Bridge.SignatureHash.bit _ z = Bridge.SignatureHash.bit _ z
  simp only [shakeMix,shakeBlock,Bridge.SignatureHash.fold_bits _ _ _ _ ⟨z,hz⟩,
    Bridge.SignatureHash.bit,UInt64.toNat_xor,Nat.testBit_xor,zeroState,Vector.getElem_replicate,
    UInt64.toNat_zero,Nat.zero_testBit,Bool.false_xor]

variable {p v n g d}

theorem squeeze {route : Nat → Nat} {count e rate : Nat} {m : Bytes}
    (h : Links p v route count (squeezeBlock rate m) (terminal p v e)) :
    Squeeze p v route count e rate m := by
  refine ⟨Vector.ext fun l hl => h.head ⟨l,hl⟩,?_⟩
  intro b hb
  unfold rateState
  split
  · rename_i more
    apply Vector.ext
    intro l hl
    have t := h.next b more ⟨l,hl⟩
    simpa only [squeezeBlock,Nat.succ_ne_zero,↓reduceIte,UInt64.xor_zero] using t.symm
  · rw [show b = count-1 by omega]
    exact Vector.ext fun l hl => (h.last ⟨l,hl⟩).symm

private theorem chain {s c : Nat} {block : Block} {last : KeccakState}
    (pos : 0 < c) (h : Links p v (fun b => slot (s+b)) c block last)
    (mix : KeccakState → Nat → KeccakState)
    (xor : ∀ a b (l : Fin 25), (mix a b)[l.val] = a[l.val] ^^^ block b l) :
    Chain p v s c mix last := by
  constructor
  · intro b hb
    apply Vector.ext
    intro l hl
    rw [xor _ _ ⟨l,hl⟩]
    cases b with
    | zero =>
      rw [prev,Vector.getElem_replicate,UInt64.zero_xor]
      exact h.head ⟨l,hl⟩
    | succ b =>
      rw [prev,h.next b hb ⟨l,hl⟩,UInt64.xor_assoc,UInt64.xor_self,UInt64.xor_zero]
  · obtain _|c := c
    · omega
    rw [prev]
    exact Vector.ext fun l hl => (h.last ⟨l,hl⟩).symm

private theorem tree_chain {s c : Nat} {wire : Wire} {last : KeccakState}
    (pos : 0 < c) (h : Links p v (fun b => slot (s+b)) c (treeBlock wire) last) :
    Chain p v s c (Bridge.StatementLeaf.absorb (Bridge.StatementLeaf.pad wire)) last :=
  chain pos h _ (Bridge.StatementLeaf.absorb_lane _)

theorem transcript (hp : Wide p) (h : HashWords p v) (w : LinearBits p v) : Transcript p v := by
  have sizes : 0 < trCount p ∧ 0 < chCount p := by rcases hp with rfl|rfl <;> decide
  have key : Links p v (fun b => slot (0+b)) (trCount p) (shakeBlock 136 (pk p v))
      (terminal p v (streams p)) := by simpa only [Nat.zero_add] using h.tr
  have hash := chain sizes.2 h.hash _ (shake_xor _)
  have eq : challengeEnd p v = dest p v := hash.final.symm
  refine ⟨chain sizes.1 key _ (shake_xor _),format w,
    chain (by decide : 0 < 1) h.mu _ (shake_xor _),hash.input,?_,?_⟩
  · rw [eq]
    apply ByteArray.ext
    apply Array.ext
    · exact (lengths p v).2.2.2.2.1.trans (Bridge.SignatureHash.firstBytes_size _ _).symm
    intro i hi hj
    have lt : i < p.challengeBytes := hi.trans_eq (lengths p v).2.2.2.2.1
    have le : p.challengeBytes ≤ 64 := by rcases hp with rfl|rfl <;> decide
    have lane : i/8 < 25 := by omega
    have b := byte_pack (fun k => (ct p v)[8*(i/8)+k]!) (i%8) (by omega)
    rw [Nat.div_add_mod] at b
    simp only [firstBytes,Array.getElem_ofFn,Bridge.SignatureHash.laneByte]
    rw [getElem!_pos (dest p v) (i/8) lane,dest,Vector.getElem_ofFn,
      ite_eq_left (show 8*(i/8) < p.challengeBytes by omega)]
    rw [getElem!_pos (ct p v) i hi] at b
    exact b.symm
  · intro l hl
    rw [eq,dest,Vector.getElem_ofFn,ite_eq_right (Nat.not_lt.mpr hl)]

theorem statement (hp : Wide p) (h : TreeWords p n g d) : Statement p n g d := by
  have len : 0 < leafCount p := by rcases hp with rfl|rfl <;> decide
  refine ⟨fun i => tree_chain len (h.leaves i),fun i => tree_chain (by decide) (h.heap i),?_⟩
  rw [child,ite_eq_left (Nat.two_pow_pos _),view,dite_eq_left (Nat.two_pow_pos _)]
  apply Vector.ext
  intro i hi
  have b := byte_pack (fun k => d[8*(i/8)+k]!) (i%8) (by omega)
  rw [Nat.div_add_mod,getElem!_pos d i hi] at b
  rw [Bridge.StatementLeaf.digestBytes,Vector.getElem_ofFn,h.digest ⟨i/8,by omega⟩]
  exact b.symm

end MldsaGkr.Reduction.Sets
