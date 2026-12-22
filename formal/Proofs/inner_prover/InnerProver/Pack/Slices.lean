import InnerProver.Pack.Record

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MldsaGkr.Lattice

theorem split_bit {x n : Nat} (y j : Nat) (hx : x < 2^n) :
    (x+(y <<< n)).testBit j = if j < n then x.testBit j else y.testBit (j-n) := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm y]
  split
  · next h =>
    have z := Nat.testBit_mod_two_pow (x+2^n*y) n j
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,decide_eq_true h,Bool.true_and] at z
    exact z.symm
  · next h =>
    have z := @Nat.testBit_shiftRight n (j-n) (x+2^n*y)
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (show 0 < 2^n by omega),Nat.div_eq_of_lt hx,
      Nat.zero_add,show n+(j-n) = j by omega] at z
    exact z.symm

theorem wires_low (x n : Nat) : wires x.testBit 0 n = bits x n := by simp [wires,bits]

theorem wires_pair {n x : Nat} (y len : Nat) (hx : x < 2^n) :
    wires (x+(y <<< n)).testBit 0 n = bits x n ∧
    wires (x+(y <<< n)).testBit n len = bits y len := by
  constructor <;> apply List.map_congr_left <;> intro j hj <;> have lt := List.mem_range.mp hj
  · rw [Nat.zero_add,split_bit _ _ hx,ite_eq_left lt]
  · rw [split_bit _ _ hx,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def answer (p : Position) (r : Nat) : Nat := (131072 - (p.z[r/256]!)[r%256]!).toNat
def hint (p : Position) (r : Nat) := (p.hints[r/256]!)[r%256]!
def roundVal (p : Position) (r : Nat) := (p.transforms[4+r/256]!.layers[0]!)[r%256]!
def rounded (d : Decoded) (i : Fin 4) (f : Fin 256) :=
  ((wApprox d.rho d.challenge d.z d.t1).get i).get f

theorem cut (r : Nat) (hr : r < 1024) : ∃ i : Fin 4, ∃ f : Fin 256,
    r = 256*i.val+f.val := ⟨⟨r/256,by omega⟩,⟨r%256,by omega⟩,by simp; omega⟩

theorem cut_get (p : Position) (i : Fin 4) (f : Fin 256) :
    let r := 256*i.val+f.val
    hint p r = (p.hints.get i).get f ∧
    roundVal p r = (p.transforms[4+i.val]!.layers[0]!)[f.val]! ∧
    answer p r = (131072 - (p.z.get i).get f).toNat := by
  simp only [hint,roundVal,answer,show (256*i.val+f.val)/256 = i.val by omega,
    show (256*i.val+f.val)%256 = f.val by omega]
  rw [getElem!_pos p.hints _ i.isLt,getElem!_pos _ f.val f.isLt,
    getElem!_pos p.z _ i.isLt,getElem!_pos _ f.val f.isLt]
  exact ⟨rfl,trivial,rfl⟩

theorem rd_bits (x : Signed) (p : Position) (d : Decoded) (r : Nat) (b : Nat)
    (hr : roundVal p r < q) :
    let v := roundVal p r
    let h := hint p r
    (valueAt x p d .rd r).testBit b = rdColumns v h (rd v).1 (rd v).2 b := by
  intro v h
  let u := v+(h.toNat <<< 23)
  let t := u+(((v+95231)/190464) <<< 24)
  change (t+(((v+95231)%190464) <<< 30)).testBit b = _
  have small : v < 8380417 := hr
  have hu : u < 2^24 := by unfold u; cases h <;> simp only [Nat.shiftLeft_eq] <;> simp <;> omega
  have ht : t < 2^30 := by unfold t; rw [Nat.shiftLeft_eq]; omega
  have div : rd v = ((v+95231)/190464,(v+95231)%190464) := by simp only [rd,γ₂]; congr 2
  rw [div,split_bit _ _ ht]
  unfold t
  rw [split_bit _ _ hu]
  unfold u
  rw [split_bit _ _ (show v < 2^23 by omega),rdColumns]
  split_ifs <;> first | omega | (rw [show b = 23 by omega]; cases h <;> rfl) | rfl

variable {x : Signed} {p : Position} {d : Decoded} {w : Words}

theorem rd_eval (h : RecordValues x w p d) (i : Fin 4) (f : Fin 256) :
    let a := circuit x p d .rd (256*i.val+f.val)
    Zeroes a ∧ (d.high.get i).get f = (value (port "digit" a.eval.2) : ℤ) := by
  let r := 256*i.val+f.val
  obtain ⟨input,y,_⟩ := h.rounding i f
  obtain ⟨hintEq,roundEq,_⟩ := cut_get p i f
  have v : roundVal p r = (rounded d i f).val := roundEq.trans input
  have lt : roundVal p r < q := by rw [v]; exact ZMod.val_lt _
  have eq : circuit x p d .rd r = Rounding (rdColumns (roundVal p r) (hint p r)
      (rd (roundVal p r)).1 (rd (roundVal p r)).2) :=
    same_program .rd (publicBit .rd r) (fun b _ => rd_bits x p d r b lt)
  rw [v,hintEq] at eq
  have a := rd_witness (rounded d i f) ((p.hints.get i).get f)
  rw [Program.exists_accepts,← eq] at a
  exact ⟨a.1,y.trans a.2⟩

-- Reverse the interval calculation of Bridge.StageZero.zd_port.
theorem zd_eval (h : RecordValues x w p d) (r : Nat) (hr : r < 1024) :
    Zeroes (circuit x p d .zd r) := by
  obtain ⟨i,f,rfl⟩ := cut r hr
  let a := answer p (256*i.val+f.val)
  have bound : 79 ≤ a ∧ a ≤ 262065 := by
    obtain ⟨_,lo,hi,_⟩ := h.z_input i f
    change 79 ≤ (131072:ℤ)-(p.z.get i).get f at lo
    change (131072:ℤ)-(p.z.get i).get f ≤ 262065 at hi
    unfold a; rw [(cut_get p i f).2.2]; omega
  change Zeroes (Response a.testBit)
  simp only [Zeroes,Response,Program.eval_allocate,Gates.zd,wires_low,Program.eval_bind,Program.eval_pure,
    Gates.constant_bits]
  simp (disch := simp) only [Gates.eval_sub,value_bits]
  have hnot (b : Bool) : (~~~b) = !b := rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,hnot,
    Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not]
  norm_num1
  omega

theorem xa_eval (c : Nat → Bool) : Zeroes (MatrixAccept c) := by
  simp [Zeroes,MatrixAccept,Program.eval_allocate,Gates.xa,Program.eval_bind,Program.eval_pure]

theorem sc_eval (c : Nat → Bool) : Zeroes (SampleChallenge c) := by
  simp [Zeroes,SampleChallenge,Program.eval_allocate,Gates.sc,Program.eval_bind,Program.eval_pure]

end MldsaGkr.Prover.Pack
