import InnerProver.Pack.Table

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

def polyBit (xs : Poly) (c r : Nat) := xs[r]!.testBit c

theorem write_done (a : Words) (xs : Poly) (bits base height : Nat) (pos : Nat → Nat)
    (sz : xs.size = height) (hh : height%64 = 0) (hb : bits ≤ 64) (ha : base%64 = 0)
    (addr : ∀ c, pos c = base+height*c) (fit : base+height*bits ≤ 64*a.size) :
    Stripe a (writePlanes a xs bits pos) base height bits 0 height false (polyBit xs) := by
  let f (w : Words) (i : Nat) :=
    (List.range' 0 bits).foldl (fun out b =>
      out.set! ((pos b+64*i)/64) (planes xs (64*i) bits)[b]!) w
  let n := ([:xs.size:64] : Std.Legacy.Range).size
  have length : 64*n = height := by simp only [n,Std.Legacy.Range.size,sz]; omega
  have fold : writePlanes a xs bits pos = (List.range' 0 n).foldl f a := by
    have e : ([:bits] : Std.Legacy.Range).size = bits := by simp
    simp only [writePlanes,Std.Legacy.Range.forIn_eq_forIn_range',e,List.forIn_pure_yield_eq_foldl,
      pure_bind,steps64,List.foldl_map]
    rfl
  rw [fold]
  let P (k : Nat) (w : Words) := Stripe a w base height bits 0 (64*k) false (polyBit xs)
  suffices P n ((List.range' 0 n).foldl f a) by dsimp only [P] at this; rwa [length] at this
  apply loop (n:=n) 0 a P
  · exact stripe_init _
  intro i w prev
  rw [Nat.zero_add]
  have size := prev.size
  have le : 64*i.val+64 ≤ height := by omega
  dsimp only [P]
  rw [Nat.mul_succ]
  apply prev.join _ (by omega)
  apply stripe_cols _ _ _ _ _ (by rw [size]; exact fit) le
  intro c hc v hv
  rw [Nat.zero_add,addr]
  have align : (base+height*c+64*i.val)%64 = 0 := by
    simp [Nat.add_mod,Nat.mul_mod,hh,ha]
  have live : base+height*c+64*i.val < 64*v.size := by
    rw [hv,size]
    exact Nat.lt_of_lt_of_le (in_stripe hc (by omega)) fit
  have step := set_full v _ (planes xs (64*i.val) bits)[c]! align live
  refine ⟨step.toChange,?_⟩
  intro j hj
  have e := (planes_eq xs (64*i.val) bits hb).2 c hc j (by omega)
  rw [step.read j hj,e]
  rfl

end MldsaGkr.Prover.Pack
