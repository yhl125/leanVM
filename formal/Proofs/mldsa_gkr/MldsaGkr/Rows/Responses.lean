import MldsaGkr.Rows.Parametric
import MLDSA.Spec.Verify

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.Parametric Gates

variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def reduce (u : List B) : Program B (List B) := do
  let (d, ge) ← sub 24 u (constant 8380417 24)
  mux ge (d.take 23) (u.take 23)

def responseWords (p : Params) (f : List B) : Program B (Outputs B) := do
  let (u, _) ← sub 24 (constant (q+p.γ₁) 24) f
  let zc ← reduce u
  let (_, lo) ← sub 20 f (constant (p.β+1) 20)
  let (_, hi) ← sub 20 f (constant (2*p.γ₁-p.β) 20)
  return ([~~~lo, hi], [("f",f), ("zc",zc)])

def response (p : Params) (col : Nat → B) : Circuit B :=
  (responseWords p (wires col 0 20)).allocate
    (if p.l = 5 then 0x7fffc7ffff7ffffefffffefffffc else 0x7fff87ffff7ffffefffffefffffc)

theorem reduce_eval (u : Nat) (hu : u < 2*q) :
    (reduce (bits u 24)).eval = bits (u % q) 23 := by
  simp (disch := simp) only [reduce, Program.eval_bind, constant_bits, eval_sub, bits_take,
    eval_mux, value_bits, decide_eq_true_eq]
  norm_num [q] at hu ⊢
  have mod_eq (a b : Nat) (h : a % 8388608 = b % 8388608) : bits a 23 = bits b 23 := by
    rw [← bits_mod a 23, ← bits_mod b 23]
    exact congrArg (fun z => bits z 23) h
  split <;> apply mod_eq <;> omega

theorem response_iff (p : Params) (hp : Wide p) (col : Nat → Bool) (zc : List Bool) :
    (∃ aux, (response p col).accepts aux fun ps => zc = port "zc" ps) ↔
      let f := word col 0 20
      let z := (p.γ₁ : Int) - f
      p.β+1 ≤ f ∧ f < 2*p.γ₁-p.β ∧ |z| < ((p.γ₁-p.β : Nat) : Int) ∧
      0 ≤ (q : Int)+z ∧ (q : Int)+z < 2*q ∧ zc = bits (z : Zq).val 23 ∧
      value zc = (z : Zq).val ∧ centered (value zc : Zq) = z := by
  have hf := word_lt col 0 20
  rw [Program.exists_accepts]
  simp only [response, Program.eval_allocate, responseWords, word_bits, Program.eval_bind,
    Program.eval_pure, constant_bits]
  simp (disch := simp) only [eval_sub, value_bits, Nat.mod_eq_of_lt hf, not_bool]
  generalize word col 0 20 = f at *
  have pg : p.γ₁ = 524288 := by rcases hp with rfl | rfl <;> rfl
  have pb : p.β < p.γ₁ := by rcases hp with rfl | rfl <;> decide
  let z := (p.γ₁ : Int) - f
  let u := q + p.γ₁ - f
  have hv : (u : Int) = (q : Int) + z := by dsimp [u, z, q]; omega
  have hu : u < 2*q := by dsimp [u, q]; omega
  have he : 2^24 + (q+p.γ₁) % 2^24 - f = 2^24 + u := by dsimp [u,q]; omega
  have hc : (z : Zq).val = u % q := by
    rw [← ZMod.val_natCast, ← Int.cast_natCast, hv, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
  have cent := centered_z p (admissible hp) z (by dsimp [z]; omega)
  have rd : (reduce (bits (2^24 + u) 24)).eval = bits (z : Zq).val 23 := by
    rw [← bits_mod _ 24, Nat.add_mod_left, bits_mod, reduce_eval u hu, hc]
  have look (a b : List Bool) : port "zc" [("f",a), ("zc",b)] = b := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_imp, forall_and, false_implies, and_true,
    look, he, rd]
  let : NeZero q := ⟨by decide⟩
  have bp : 0 < p.β := by rcases hp with rfl | rfl <;> decide
  simp only [forall_eq, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]
  have vv : value (bits (z : Zq).val 23) = (z : Zq).val := by
    rw [value_bits_lt _ _ (by rw [hc]; unfold q; omega)]
  constructor
  · rintro ⟨⟨lo,hi⟩,rfl⟩
    rw [vv, ZMod.natCast_zmod_val]
    rw [abs_lt]
    dsimp [z, q] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, rfl, rfl, cent⟩
  · rintro ⟨lo,hi,_,_,_,eq,_⟩
    exact ⟨⟨by omega, by omega⟩,eq⟩

theorem response65 : type_of% (response_iff p65 wide65) := response_iff p65 wide65
theorem response87 : type_of% (response_iff p87 wide87) := response_iff p87 wide87

def packedZ (p : Params) (raw : Bytes) (i j b : Nat) :=
  (BytesToBits raw)[n*p.zBits*i+p.zBits*j+b]!

theorem response_norm (p : Params) (hp : Wide p) (raw : Bytes)
    (valid : ∀ i < p.l, ∀ j < n, ∃ aux, (response p (packedZ p raw i j)).accepts aux (fun _ => True)) :
    p.zInRange ((decodeZ p raw).map toRq) = true ∧
    ∀ i < p.l, ∀ j < n, ∀ zc, (∃ aux, (response p (packedZ p raw i j)).accepts aux
      fun ps => zc = port "zc" ps) → value zc = (((decodeZ p raw)[i]!)[j]! : Zq).val := by
  have read (i j : Nat) (hi : i < p.l) (hj : j < n) :
      ((decodeZ p raw)[i]!)[j]! = (p.γ₁ : Int) - word (packedZ p raw i j) 0 20 := by
    rw [get_decodeZ p (admissible hp) raw i j hi hj]
    have hz : p.zBits = 20 := by rcases hp with rfl | rfl <;> rfl
    unfold word packedZ
    simp only [hz, Nat.zero_add]
  constructor
  · rw [Params.zInRange, decide_eq_true_eq, residue_norm_iff_coeff_bound p (admissible hp) _
      (decodeZ_inRange p (admissible hp) raw)]
    intro i hi j hj
    rw [read i j hi hj]
    obtain ⟨aux, cs, ps, he, hz, _⟩ := valid i hi j hj
    have h := (response_iff p hp _ (port "zc" ps)).mp ⟨aux, cs, ps, he, hz, rfl⟩
    have := h.2.2.1
    omega
  · intro i hi j hj zc hz
    rw [read i j hi hj]
    exact ((response_iff p hp _ _).mp hz).2.2.2.2.2.2.1

end MldsaGkr.Rows.Parametric
