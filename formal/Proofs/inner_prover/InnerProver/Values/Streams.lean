import InnerProver.Values.Output
import InnerProver.Values.Model

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs
open Bridge.BallPrefix Bridge.RejectionPrefix

theorem option_forIn {α : Type} (xs : List Nat) (a : α)
    (f : Nat → α → Option (ForInStep α)) (g : α → Nat → Option α)
    (eq : ∀ i v, f i v = ForInStep.yield <$> g v i) :
    forIn xs a f = xs.foldlM g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, eq, List.foldlM_cons]
    cases g a i <;> simp [ih]

theorem pure_forIn {α : Type} (xs : List Nat) (a : α)
    (f : Nat → α → Option (ForInStep α)) (g : α → Nat → α)
    (eq : ∀ i v, f i v = some (.yield (g v i))) :
    forIn xs a f = some (xs.foldl g a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => rw [List.forIn_cons, eq]; exact ih _

theorem prefix_add (s : ShakeStream) (n k : Nat) :
    prefixBytes s (n+k) = prefixBytes s n ++ prefixBytes (advance s n) k := by
  induction n generalizing s with
  | zero => simp [prefixBytes,advance]
  | succ n ih => simp [Nat.succ_add,prefixBytes,advance,ih]

theorem take_bytes (s : ShakeStream) (n k : Nat) (h : k ≤ n) :
    (bytes s n).extract 0 k = bytes s k := by
  rw [← Array.toList_inj, Array.toList_extract, bytes_eq, bytes_eq,
    show n = k+(n-k) by omega, prefix_add]
  simp [List.extract]

theorem bytes_hash (w : Words) (bank start blocks len : Nat) (a : Bytes)
    (hb : 16 ≤ bank) (hi : bank < 20) (hc : blocks = a.size/136+1)
    (hs : a.size+1 < (a.size/136+1)*136) (hl : len ≤ 136) :
    (sponge w bank start blocks a.data).2.extract 0 len = (SHAKE256 a len).data := by
  rw [sponge_bytes (r:=136) w start blocks 0 hi (ite_eq_right (by omega)) ⟨.inr rfl,hs⟩ hc]
  exact take_bytes _ _ _ hl

abbrev Triple := UInt8 × UInt8 × UInt8

def tripleAt (v : Array UInt8) (j : Nat) : Triple := (v[3*j]!,v[3*j+1]!,v[3*j+2]!)

def candidate (t : Triple) : Nat := t.1.toNat + 256*t.2.1.toNat + 65536*(t.2.2.toNat%128)

theorem candidate_bound (t : Triple) : candidate t < 2^23 := by
  have := t.1.toNat_lt
  have := t.2.1.toNat_lt
  unfold candidate
  omega

theorem decode_eq (t : Triple) :
    decode t = if candidate t < q then some (candidate t : Zq) else none := rfl

theorem triples_size (s : ShakeStream) (m : Nat) : (triples s m).length = m := by
  induction m generalizing s <;> simp [triples, *]

theorem triples_at (s : ShakeStream) (m j : Nat) (hj : j < m) :
    (triples s m)[j]! = tripleAt (bytes s (3*m)) j := by
  unfold tripleAt
  simp only [← Array.getElem!_toList, bytes_eq]
  induction m generalizing s j with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ, show 3*m+3 = 3+(3*m) by omega]
    simp only [triples, Nat.succ_add, Nat.zero_add, prefixBytes]
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [Nat.mul_succ, Nat.add_assoc, List.getElem!_cons_succ, nextTriple]
        using ih (nextTriple s).2 j (by omega)

theorem tag_bytes (rho : Bytes) (s : Fin 16) :
    rho.data ++ #[(s.val%4).toUInt8, (s.val/4).toUInt8] =
      (rho ++ IntegerToBytes (s.val%4) 1 ++ IntegerToBytes (s.val/4) 1).data := by
  have labels : ∀ s : Fin 16, #[(s.val%4).toUInt8,(s.val/4).toUInt8] =
      (IntegerToBytes (s.val%4) 1).data ++ (IntegerToBytes (s.val/4) 1).data := by decide +kernel
  rw [labels, ← Array.append_assoc, ByteArray.data_append, ByteArray.data_append]

def stream (rho : Bytes) (s : Fin 16) := matrixStream rho ⟨s.val/4,by omega⟩ ⟨s.val%4,by omega⟩

theorem matrix_bytes (rho : Bytes) (len : rho.size = 32) (s : Fin 16) (w : Words) :
    (sponge w s.val 0 6 (rho.data ++ #[(s.val%4).toUInt8, (s.val/4).toUInt8])).2 =
      bytes (stream rho s) (3*336) := by
  have size : (rho.data ++ #[(s.val%4).toUInt8, (s.val/4).toUInt8]).size = 34 := by
    change rho.data.size = 32 at len
    simp [len]
  rw [sponge_bytes (r:=168) w 0 6 5 (by omega) (ite_eq_left s.isLt)
    ⟨.inl rfl, by rw [size]; decide⟩ (by rw [size]), tag_bytes]
  rfl

end MldsaGkr.Prover.Values
