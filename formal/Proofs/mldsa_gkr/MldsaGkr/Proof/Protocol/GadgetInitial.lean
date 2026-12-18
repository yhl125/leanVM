import MldsaGkr.Proof.Protocol.SelectionLayer
import MldsaGkr.Reduction.GadgetLayer.Family

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
noncomputable section

private theorem take_ofFn {n m} (f : Fin n → E) (h : m ≤ n) :
    (List.ofFn f).take m = List.ofFn (fun i : Fin m => f (i.castLE h)) := by
  apply List.ext_getElem
  · simp [h]
  · intro j hj _
    simp only [List.getElem_take,List.getElem_ofFn]
    rfl

private theorem splitList {m n} (r : Fin (m+n) → E) :
    (List.ofFn r).take m = List.ofFn (fun i : Fin m => r (i.castAdd n)) ∧
    (List.ofFn r).drop m = List.ofFn (fun j : Fin n => r (j.natAdd m)) := by
  have e : List.ofFn r = List.ofFn (fun i : Fin m => r (i.castAdd n)) ++
      List.ofFn (fun j : Fin n => r (j.natAdd m)) := List.ofFn_add
  rw [e]
  constructor
  · simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn (fun i : Fin m => r (i.castAdd n)))
      (l₂ := List.ofFn (fun j : Fin n => r (j.natAdd m))))
  · simpa only [List.length_ofFn] using (List.drop_left (l₁ := List.ofFn (fun i : Fin m => r (i.castAdd n)))
      (l₂ := List.ofFn (fun j : Fin n => r (j.natAdd m))))

def nativeInitial (bits live : Nat) (start : List E) : GadgetClaim :=
  let w := (eqKernel (start.drop bits)).take live
  ⟨sumE w,eqKernel (start.take 4),(start.take bits).drop 4,w⟩

theorem native_initial {k n} (r : Fin ((4+k)+Nat.clog 2 n) → E) :
    nativeInitial (4+k) n (List.ofFn r) =
      wireClaim (initial r (publicValue (k := 4+k) (t := Nat.clog 2 n) n r)) := by
  let d := Nat.clog 2 n
  let bound := Nat.le_pow_clog (b := 2) (by decide) n
  let w := fun j : Fin n => weight (fun i : Fin d => r (i.natAdd (4+k))) ((address _).symm (j.castLE bound))
  have eq : (eqKernel ((List.ofFn r).drop (4+k))).take n = List.ofFn w := by
    rw [(splitList r).2,kernel_ofFn,take_ofFn _ bound]
  have total : sumE (List.ofFn w) = publicValue (k := 4+k) (t := d) n r := by
    rw [LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,List.sum_ofFn,publicValue,sum_filter]
    apply Fintype.sum_of_injective (Fin.castLE bound) (Fin.castLE_injective bound)
    · intro j hj
      have out : ¬j.val < n := fun hi => hj ⟨⟨_,hi⟩,rfl⟩
      simp [out]
    · intro j
      simp [w,j.isLt]
  let inst := fun i : Fin (4+k) => r (i.castAdd d)
  have low : (List.ofFn r).take 4 = List.ofFn (fun i : Fin 4 => inst (i.castAdd k)) := by
    rw [take_ofFn _ (by lia)]
    rfl
  have high : ((List.ofFn r).take (4+k)).drop 4 = List.ofFn (fun j : Fin k => inst (j.natAdd 4)) := by
    rw [(splitList r).1]
    exact (splitList inst).2
  simp only [nativeInitial,wireClaim,initial,eq,total,low,kernel_ofFn,high]
  rfl

end
end MldsaGkr.Proof.Protocol
