import InnerProver.Pack.Echo

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec
variable {w : Words}

def Clean (w : Words) : Prop := w.size = 43026 ∧ ∀ i, 8192 ≤ i → i < 43026 → w[i]! = 0

def Sampler (e : Nat) : Prop := e < 16 ∨ e = 19
def first (e : Nat) := if e < 16 then 0 else 18
def span (e : Nat) := if e < 16 then 6 else 2
def sampleWord (e b j : Nat) := tap e (first e) (span e) b (j/8)
def sampleBit (e b j i : Nat) := 64*sampleWord e b j+(8*(j%8)+i)

theorem sampleBound {e b j : Nat} (he : Sampler e) (hb : b < span e) (hj : j < rate e) :
    sampleWord e b j < 8192 := by
  simp only [Sampler,span,rate,sampleWord,tap,first,blockSlot,SignatureHash.slot,term,iw] at *
  split_ifs at * <;> omega

theorem high_clear {e s k i : Nat} (h : Safe e s k) (hi : 8192 ≤ i) : clearAt e s k i := by
  constructor
  · intro b hb l hl
    have := h.slot hb
    unfold iw; omega
  · intro l hl
    have := h.1
    simp only [term,iw]; omega

theorem sample_clear {e s k u b j : Nat} (h : Safe e s k) (hu : Sampler u)
    (_hb : b < span u) (hj : j < rate u)
    (dis : (u < 16 → u ≠ e) ∧ (u = 19 → e ≠ 19 ∧ (e < 16 ∨ s+k ≤ 18 ∨ 20 ≤ s))) :
    clearAt e s k (sampleWord u b j) := by
  obtain ⟨he,hs⟩ := h
  have l : j/8 < 25 := by unfold rate at hj; split at hj <;> omega
  have u22 : u < 22 := by unfold Sampler at hu; omega
  have sub : Safe u (first u) (span u) := by
    unfold Safe first span; unfold Sampler at hu; split_ifs <;> omega
  have d : u ≠ e := by unfold Sampler at hu; omega
  have sep (a : Nat) (ha : a < k) (hit : b+1 < span u) :
      blockSlot e s a ≠ blockSlot u (first u) (b+1) := by
    unfold Sampler at hu
    simp only [span] at hit
    simp only [blockSlot,first,SignatureHash.slot]
    split_ifs at * <;> omega
  unfold sampleWord tap
  constructor
  · intro a ha z hz
    have t := Safe.slot (e:=e) (s:=s) (k:=k) ⟨he,hs⟩ ha
    split
    · next hit =>
      have := sep a ha hit
      have := sub.slot hit
      unfold iw; omega
    · simp only [term,iw]; omega
  · intro z hz
    split
    · next hit =>
      have := sub.slot hit
      simp only [term,iw]; omega
    · simp only [term,iw]
      intro eq
      have key : (25*e+z)%14 = (25*u+j/8)%14 := by omega
      rw [key] at eq
      omega

theorem at_word (w : Words) (k i : Nat) (hi : i < 64) : atBit w (64*k+i) = lsb i w[k]! := by
  rw [atBit,show (64*k+i)%64 = i by omega,show (64*k+i)/64 = k by omega]

def Reads (w : Words) (e : Nat) (a : Array UInt8) : Prop :=
  ∀ b < span e, ∀ j < rate e, ∀ i < 8,
    atBit w (sampleBit e b j i) = a[b*rate e+j]!.toNat.testBit i

theorem Reads.copy {e : Nat} {a : Array UInt8} {v : Words} (h : Reads w e a)
    (same : ∀ b < span e, ∀ j < rate e, ∀ i < 8,
      atBit v (sampleBit e b j i) = atBit w (sampleBit e b j i)) : Reads v e a :=
  fun b hb j hj i hi => (same b hb j hj i hi).trans (h b hb j hj i hi)

theorem read_new (hw : w.size = 43026) {e : Nat} (he : Sampler e) {a : Array UInt8}
    (ha : a.size < rate e) :
    let result := sponge w e (first e) (span e) a
    Reads result.1 e result.2 := by
  have h : Safe e (first e) (span e) := by
    unfold Safe first span; unfold Sampler at he; split_ifs <;> omega
  intro result b hb j hj i hi
  rw [sampleBit,at_word _ _ _ (by omega)]
  exact (echo hw h ha b j i hb hj hi).symm

theorem Clean.run (hw : Clean w) {e s k : Nat} (h : Safe e s k) (a : Array UInt8) :
    Clean (sponge w e s k a).1 :=
  ⟨(sponge_keep hw.1 h a).1,fun i lo hi =>
    ((sponge_keep hw.1 h a).2 i hi (high_clear h lo)).trans (hw.2 i lo hi)⟩

theorem Reads.run {e s k u : Nat} {a : Array UInt8} (r : Reads w u a) (hw : w.size = 43026)
    (hu : Sampler u) (h : Safe e s k)
    (dis : (u < 16 → u ≠ e) ∧ (u = 19 → e ≠ 19 ∧ (e < 16 ∨ s+k ≤ 18 ∨ 20 ≤ s))) (x : Array UInt8) :
    Reads (sponge w e s k x).1 u a := by
  apply r.copy
  intro b hb j hj i hi
  have bd := sampleBound hu hb hj
  rw [sampleBit,at_word _ _ _ (by omega),at_word _ _ _ (by omega),
    (sponge_keep hw h x).2 _ (by omega) (sample_clear h hu hb hj dis)]

theorem Clean.start (h : Clean w) (x : Signed) (p : Position) (d : Decoded) :
    Memory x p d w w (fun _ => False) := by
  refine ⟨h.1,fun _ _ => rfl,?_⟩
  intro z c hc j hj
  have b := z.bounds
  have lt : z.base+z.rows*c+j < z.limit := in_stripe hc hj
  left
  refine ⟨?_,id⟩
  rw [atBit,h.2 _ (by omega) (by omega),lsb_zero]

end MldsaGkr.Prover.Pack
