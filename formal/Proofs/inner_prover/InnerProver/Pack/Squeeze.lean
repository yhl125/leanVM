import InnerProver.Values.All

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge.RejectionPrefix Bridge.BallPrefix MLDSA.Spec

def absorbBytes (a : Array UInt8) (r : Nat) (u : KeccakState) (b : Nat) :=
  keccakF1600 (Vector.ofFn fun i => if i.val < r/8 then
    lane (frame a r) (b*r+8*i.val) u[i.val] else u[i.val])

theorem byte_init (a : Array UInt8) (r : Nat) (h : Fits r a) :
    shakeInit r (BytesToBits ⟨a⟩) =
    ⟨(List.range' 0 (a.size/r+1)).foldl (absorbBytes a r) (Vector.replicate 25 0),r,0⟩ := by
  rw [(initial h 0 0 #[]).1]
  suffices ∀ k ≤ a.size/r+1, (runSpin a r 0 0 #[] k).1 =
      (List.range' 0 k).foldl (absorbBytes a r) (Vector.replicate 25 0) by
    rw [this _ le_rfl]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spin_succ,spin_state,ite_eq_left (by omega),ih (by omega),
      List.range'_1_concat,List.foldl_append,Nat.zero_add,List.foldl_cons,List.foldl_nil,absorbBytes]
    apply congrArg keccakF1600
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact mix_lane a r k _ ⟨i,hi⟩

def short (a : Array UInt8) (r : Nat) : ShakeStream :=
  ⟨absorbBytes a r (Vector.replicate 25 0) 0,r,0⟩

theorem short_init (a : Array UInt8) (r : Nat) (hr : r = 168 ∨ r = 136) (h : a.size + 1 < r) :
    shakeInit r (BytesToBits ⟨a⟩) = short a r := by
  have small := Nat.div_eq_of_lt (show a.size < r by omega)
  rw [byte_init a r ⟨hr, by rwa [small,Nat.zero_add,one_mul]⟩,small]
  rfl

end MldsaGkr.Prover.Pack
