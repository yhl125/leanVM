import MldsaGkr.Lattice.Params
import MldsaGkr.Rows.Assignments
import MldsaGkr.Rows.Responses
import MldsaGkr.Rows.Decomposition
import MldsaGkr.Rows.Views

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Rows Rows.Parametric

abbrev Stack (P : Nat) := Fin (P * 131072) → BitVec 64
abbrev View := Nat → UInt64
abbrev Col := Nat → Bool

def position {P : Nat} (g : Stack P) (i : Fin P) (w : Nat) : UInt64 :=
  if h : w < 131072 then ⟨g ⟨i.val + P*w, calc
    _ < P*(w+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ h⟩⟩ else 0

def bitAt (v : View) (b : Nat) := (v (b/64)).toBitVec.getLsbD (b%64)
def plane (v : View) (base stride i b : Nat) := bitAt v (base + stride*b + i)
def raw (v : View) (base len : Nat) := bytesFromBits len (fun i => bitAt v (base+i))

theorem interleaved {P : Nat} (g : Stack P) (i : Fin P) (b : Nat) (h : b < 2^23) :
    ∃ a : Fin (P*131072), a.val = i.val + P*(b/64) ∧
      bitAt (position g i) b = (g a).getLsbD (b%64) := by
  unfold bitAt position
  rw [dite_eq_left (show b/64 < 131072 by omega)]
  exact ⟨_,rfl,rfl⟩

variable (p : Params) (v : View)

def pickSet (small large : Nat) := if p.k = 6 then small else large
def pk := raw v (pickSet p 2359296 4292608) p.pkBytes
def message := raw v (pickSet p 4060160 6690816) 32
def sig := raw v (pickSet p 1048576 2097152) p.sigBytes
def muTail := raw v (pickSet p 3211776 5559808) 34
def high := raw v (pickSet p 2564096 4915200) p.w1Bytes
def rho := (pk p v).extract 0 32
def ct := (sig p v).extract 0 p.challengeBytes
def body := (sig p v).extract p.challengeBytes p.hintOffset
def hints := (sig p v).extract p.hintOffset (sig p v).size

theorem lengths :
    (pk p v).size = p.pkBytes ∧ (message p v).size = 32 ∧ (sig p v).size = p.sigBytes ∧
    (rho p v).size = 32 ∧ (ct p v).size = p.challengeBytes ∧
    (body p v).size = p.l*p.zBytes ∧ (hints p v).size = p.ω+p.k := by
  simp only [pk, message, sig, rho, ct, body, hints, raw, ByteArray.size_extract,
    size_bytesFromBits, Params.pkBytes, Params.sigBytes, Params.endpointOffset, Params.hintOffset]
  exact ⟨trivial,trivial,trivial,by omega,by omega,by omega,by omega⟩

-- Coordinates are local to the position, before word interleaving.
def rd := plane v (pickSet p 2625536 4976640) 2048
def zd := plane v (pickSet p 2938880 5289984) 2048
def xa (s u : Nat) := plane v (pickSet p 1081344 2162688) (pickSet p 16384 32768) (512*s+u)
def sc := plane v (pickSet p 3190784 5539840) 512
def sj := plane v (pickSet p 4554112 7348608) 64
def sb (r : Nat) (k : Fin 256) := plane v (pickSet p 2146304 4325376) 16384 (256*r+k.val)
def hd (s : Fin 128) := plane v (pickSet p 4539648 7330048) 128 s.val
def he := plane v (pickSet p 4554816 7349312) 1 0
def ah := plane v (pickSet p 2375680 4538368) (pickSet p 8192 16384)
def quotient := plane v (pickSet p 2572288 4923392) 2048
def stage (m h k b : Nat) := plane v (pickSet p 3212288 5560320) 256 k (23*(8*m+h)+b)
def aux (m h k b : Nat) := plane v (pickSet p 4060416 6691072) 128 k (26*(8*m+h)+b)

def stream (r : Fin p.k) (j : Fin p.l) := p.l*r.val+j.val

theorem stream_lt (r : Fin p.k) (j : Fin p.l) : stream p r j < p.k*p.l := by
  have le := Nat.mul_le_mul_left p.l r.isLt
  rw [Nat.mul_succ, Nat.mul_comm p.l p.k] at le
  unfold stream
  omega

theorem stream_inj {r r' : Fin p.k} {j j' : Fin p.l}
    (e : stream p r j = stream p r' j') : r = r' ∧ j = j' := by
  have pos := Nat.zero_lt_of_lt j.isLt
  have get (a : Fin p.k) (b : Fin p.l) : stream p a b / p.l = a.val := by
    rw [stream, Nat.add_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt b.isLt, zero_add]
  have er := (get r j).symm.trans ((congrArg (· / p.l) e).trans (get r' j'))
  rw [stream, stream, er] at e
  exact ⟨Fin.ext er, Fin.ext (Nat.add_left_cancel e)⟩

end MldsaGkr.Bridge.Sets
