import InnerProver.Pack.Squeeze

namespace MldsaGkr.Prover.Pack.Dummy
open Inputs Values Bridge.RejectionPrefix Bridge.BallPrefix MLDSA.Spec
open MLDSA.Lemmas.ZEncoding

-- Little-endian literals below are witnesses for closed kernel reductions.
def octets (x len : Nat) : Bytes := ⟨⟨(List.range len).map fun i => (x >>> (8*i)).toUInt8⟩⟩
def chunk (x w i : Nat) := (x >>> (w*i)) % 2^w
def word (x : Nat) := chunk x 24
def key : Bytes := pk padding
def signed : Bytes := sig padding
def rho := key.extract 0 32
def challenge : Bytes := ⟨Bridge.StatementTree.dummy.sigPrefix.toArray⟩

@[simp] theorem size_octets (x n : Nat) : (octets x n).size = n := by
  simp [octets,ByteArray.size,Array.size]

theorem octets_get (x n i : Nat) (hi : i < n) :
    (octets x n)[i]! = (x >>> (8*i)).toUInt8 := by
  rw [getElem!_pos _ _ (by simpa)]
  change ((List.range n).map fun j => (x >>> (8*j)).toUInt8)[i]'(by simpa) = _
  rw [List.getElem_map,List.getElem_range]

theorem octets_bit (x n i : Nat) (hi : i < 8*n) :
    (BytesToBits (octets x n))[i]! = x.testBit i := by
  rw [get_bytesToBits _ _ (by simpa),octets_get _ _ _ (by omega)]
  change ((x >>> (8*(i/8))) % 2^8).testBit _ = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true (by omega),Bool.true_and,
    show 8*(i/8)+i%8 = i by omega]

theorem chunk_bit (x w i j : Nat) (hj : j < w) :
    (chunk x w i).testBit j = x.testBit (w*i+j) := by
  simp [chunk,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hj]

theorem chunk_eq (x w i : Nat) :
    bitValue (fun j => x.testBit (w*i+j)) w = chunk x w i := by
  rw [← bitValue_of_testBit (chunk x w i) w (Nat.mod_lt _ (by positivity))]
  exact bitValue_congr _ fun j hj => (chunk_bit x w i j hj).symm

theorem rho_size : rho.size = 32 := by
  rw [rho,ByteArray.size_extract,show key.size = 1312 from padding.pk.size_toArray]; rfl

theorem ch_size : challenge.size = 32 := Bridge.StatementTree.dummy.sigPrefix.size_toArray

def Matches (r j : Fin 4) (a : Nat) :=
  ((acceptedPrefix (matrixStream rho r j) 336).take 256).map ZMod.val =
    (List.range 256).map (word a)

theorem seed_init (r j : Fin 4) :
    matrixStream rho r j = short (rho ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1).data 168 := by
  apply short_init _ _ (.inl rfl)
  change (rho ++ _ ++ _ : Bytes).size + 1 < 168
  rw [ByteArray.size_append,ByteArray.size_append,rho_size]
  simp [IntegerToBytes,ByteArray.size]

theorem hits {r j : Fin 4} {a : Nat} (h : Matches r j a) :
    256 ≤ (acceptedPrefix (matrixStream rho r j) 336).length := by
  have he := congrArg List.length h
  simp only [List.length_map,List.length_take,List.length_range] at he
  omega

theorem sample {r j : Fin 4} {a : Nat} (h : Matches r j a) (f : Fin 256) :
    ((Lattice.samples rho r j).get f).val = word a f.val := by
  have ht := hits h
  unfold Lattice.samples
  refine (congrArg ZMod.val (rejNTTPoly_prefix rho rho_size r j ht f)).trans ?_
  have e := congrArg (fun v : List Nat => v[f.val]!) h
  have hl : f.val < ((acceptedPrefix (matrixStream rho r j) 336).take 256 |>.map ZMod.val).length := by
    simp [f.isLt,show f.val < (acceptedPrefix (matrixStream rho r j) 336).length by omega]
  rw [getElem!_pos (((acceptedPrefix (matrixStream rho r j) 336).take 256).map ZMod.val) f.val hl,
    getElem!_pos ((List.range 256).map (word a)) f.val (by simp [f.isLt]),List.getElem_map,
    List.getElem_take,List.getElem_map,List.getElem_range] at e
  exact e

end MldsaGkr.Prover.Pack.Dummy
