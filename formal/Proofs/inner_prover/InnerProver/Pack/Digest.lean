import InnerProver.Pack.Data

namespace MldsaGkr.Prover.Pack.Dummy
open Values Bridge.SignatureHash MLDSA.Spec

set_option maxRecDepth 32768
set_option maxHeartbeats 600000

def paddedByte (x n j : Nat) : UInt8 :=
  if j < n then (x >>> (8*j)).toUInt8 else if j = n then 31 else
    if j+1 = (n/136+1)*136 then 128 else 0

def absorb (x n : Nat) (u : KeccakState) (b : Nat) :=
  keccakF1600 (Vector.ofFn fun i => if i.val < 17 then
    (List.range' 0 8).foldl (fun v j => v ^^^
      ((paddedByte x n (b*136+8*i.val+j)).toUInt64 <<< (8*j).toUInt64)) u[i.val]
      else u[i.val])

private theorem fold_eq {α : Type} {xs : List Nat} {f g : α → Nat → α} {init : α}
    (h : ∀ j ∈ xs, ∀ v, f v j = g v j) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,h i (by simp)]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem absorb_eq (x n b : Nat) (hn : n+1 < (n/136+1)*136) (hb : b < n/136+1)
    (u : KeccakState) :
    absorbBytes (octets x n).data 136 u b = absorb x n u b := by
  have len : (octets x n).data.size = n := size_octets ..
  have fit : Fits 136 (octets x n).data := ⟨.inr rfl,by rwa [len]⟩
  unfold absorbBytes absorb
  apply congrArg keccakF1600
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn,Vector.getElem_ofFn]
  change (if i < 17 then lane _ _ _ else _) = _
  split
  · next hl =>
    unfold lane
    apply fold_eq
    intro j hj v
    have bound : j < 8 := by simpa using hj
    dsimp only
    rw [pad_byte fit _ (by rw [len]; omega),len,paddedByte]
    by_cases h : b*136+8*i+j < n
    · simp only [h,ite_true]
      have e : (octets x n).data[b*136+8*i+j]! = (x >>> (8*(b*136+8*i+j))).toUInt8 := by
        rw [getElem!_pos _ _ (by omega),← octets_get _ _ _ h,getElem!_pos _ _ (by simpa)]
        rfl
      rw [e]
    · simp [h]
  · rfl

def shortHash (x n len : Nat) := firstBytes
  ((List.range' 0 (n/136+1)).foldl (absorb x n) (Vector.replicate 25 0)) len

theorem shortHash_eq (x n len : Nat) (hn : n+1 < (n/136+1)*136) (hl : len ≤ 136) :
    SHAKE256 (octets x n) len = shortHash x n len := by
  have size : (octets x n).data.size = n := size_octets ..
  have h := byte_init (octets x n).data 136 ⟨.inr rfl,by rwa [size]⟩
  rw [size] at h
  change shakeInit 136 (BytesToBits (octets x n)) = _ at h
  rw [SHAKE256,SHAKE256Bits,h,squeeze_eq _ _ hl,shortHash]
  apply congrArg (fun a => firstBytes a len)
  apply fold_eq
  intro b hb u
  exact absorb_eq x n b hn (by simpa using hb) u

end MldsaGkr.Prover.Pack.Dummy
