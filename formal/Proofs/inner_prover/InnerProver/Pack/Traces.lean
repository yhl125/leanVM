import InnerProver.Pack.Stage

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Lattice PhysicalGadgets

variable {m : Nat} {g : Records.Stack (2^m)} {i : Fin (2^m)}
  {x : Signed} {p : Position} {d : Decoded}
namespace Layout

theorem stage (h : Layout g i x p d) (u : Fin 13) {y : Rq}
    (eq : p.transforms[u.val]! = trace y) (s : Fin 9) (f : Fin 256) :
    W g i u s f = ((stages y s).get f : ℤ) := by
  by_cases hz : s = 0
  · subst s
    rw [h.stage0,eq,show (trace y).layers[0]! = _ from trace_layer y 0,layer_get]
  let j : Fin 8 := ⟨s.val-1,by omega⟩
  have nz : s.val ≠ 0 := by omega
  have small := lt_trans (stage_bound y s f) (show q < 2^23 by decide)
  unfold W
  apply congrArg Nat.cast
  apply bit_of _ small
  intro b hb
  rw [stageBit,ite_eq_right nz]
  have e := h.read (.layer u j) b hb f f.isLt
  change MatrixRows.plane g i (outputBase u j 0 + 256*b+f.val) =
    ((p.transforms[u.val]!.layers[j.val+1]!)[f.val]!).testBit b at e
  rw [show j.val+1 = s.val by dsimp [j]; omega,eq,trace_layer,layer_get,
    show outputBase u j 0 + 256*b = outputBase u (s.val-1) b by unfold outputBase; dsimp [j]; omega] at e
  exact e

theorem layer (h : Layout g i x p d) (u : Fin 13) (f : Fin 256) :
    W g i u 8 f = ((p.transforms[u.val]!.layers[8]!)[f.val]! : ℤ) := by
  obtain ⟨_,v⟩ := h.values
  obtain ⟨y,e⟩ := transform v u
  rw [h.stage u e,e,trace_last]; rfl

theorem flag_fields (h : Layout g i x p d) (u : Fin 13) {y : Rq}
    (eq : p.transforms[u.val]! = trace y) (s : Fin 8) (j : Fin 128) :
    let v := atRow (stages y s.castSucc) s j
    kPrime g i u s j = (v.quotient : ℤ) ∧ flag g i 24 u s j = (v.ep.toNat : ℤ) ∧
    flag g i 25 u s j = (v.em.toNat : ℤ) := by
  intro v
  let a := ((trace y).aux[s.val]!)[j.val]!
  have bit (b : Nat) (hb : b < 26) : auxBit g i u s j b = a.testBit b := by
    have e := h.read (.aux u s) b hb j j.isLt
    change MatrixRows.plane g i (auxBase u s 0 + 128*b+j.val) =
      ((p.transforms[u.val]!.aux[s.val]!)[j.val]!).testBit b at e
    rw [eq,show auxBase u s 0 + 128*b = auxBase u s b by unfold auxBase; omega] at e
    exact e
  obtain ⟨lt,qv,ep,em⟩ := trace_flags y s j
  change a < 2^26 at lt
  change a % 2^24 = v.quotient at qv
  change a / 2^24 % 2 = v.ep.toNat at ep
  change a / 2^25 = v.em.toNat at em
  refine ⟨?_,?_,?_⟩
  · unfold kPrime
    apply congrArg Nat.cast
    rw [← qv]
    apply bit_of _ (Nat.mod_lt _ (by decide))
    intro b hb
    rw [bit b (by omega),Nat.testBit_mod_two_pow,decide_eq_true hb,Bool.true_and]
  · unfold flag
    rw [bit 24 (by decide),Nat.testBit_eq_decide_div_mod_eq,ep]
    cases v.ep <;> rfl
  · unfold flag
    rw [bit 25 (by decide),Nat.testBit_eq_decide_div_mod_eq,em]
    cases v.em <;> rfl

theorem residuals (h : Layout g i x p d) (u : Fin 13) :
    Residuals (W g i u) (kPrime g i u) (flag g i 24 u) (flag g i 25 u) := by
  obtain ⟨_,v⟩ := h.values
  obtain ⟨y,eq⟩ := transform v u
  intro s j
  obtain ⟨k,ep,em⟩ := h.flag_fields u eq s j
  obtain ⟨ok,plus,minus⟩ := butterfly_ok y s j
  obtain ⟨_,_,_,_,_,_,_,_,mul,sum⟩ := ok
  have tw : twiddle s j = (zeta s j : ℤ) := by unfold twiddle zeta slot; congr 1
  dsimp only
  rw [h.stage u eq,h.stage u eq,h.stage u eq,h.stage u eq,plus,minus,k,ep,em,tw]
  constructor
  · exact sub_eq_zero.mpr mul
  · rw [sum,sub_mul]
    omega

theorem quotient (h : Layout g i x p d) (r : Fin 4) (f : Fin 256) :
    K g i (rowAddr r f) = (p.quotients[r.val*256+f.val]! : ℤ) := by
  obtain ⟨_,v⟩ := h.values
  unfold K
  apply congrArg Nat.cast
  apply bit_of _ (v.pointwise r f).2.2.1
  intro b hb
  have e := h.read .quotient b hb (r.val*256+f.val) (by change _ < 1024; omega)
  rw [quotientBit,rowAddr]
  dsimp only
  rw [show f.val+256*r.val = r.val*256+f.val by omega]
  exact e

end Layout

end MldsaGkr.Prover.Pack
