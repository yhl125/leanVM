import MldsaGkr.Bridge.Sets.Chains
import MldsaGkr.Bridge.BallPrefix
import MldsaGkr.Bridge.MatrixRows.Prefix

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Rows.Parametric
open SignatureHash (padded laneByte slot)
open SamplerStreams (blockState squeeze_byte)
open BallPrefix (prefixBytes squeeze_parts)
open MatrixRows (Triple tripleAt byteAt candidate)
open RejectionPrefix (nextTriple)

variable (p : Params) (v : View)

def rateState (route : Nat → Nat) (count e b : Nat) :=
  if b+1 < count then state p v (route (b+1)) 0 else terminal p v e

structure Squeeze (route : Nat → Nat) (count e rate : Nat) (seed : Bytes) : Prop where
  input : state p v (route 0) 0 =
    shakeMix rate (BytesToBits seed) (Vector.replicate 25 0) 0
  link : ∀ b < count, rateState p v route count e b = out p v (route b)

def xof (route : Nat → Nat) (count e rate t : Nat) :=
  laneByte (rateState p v route count e (t/rate)) (t%rate)

def seed (r : Fin p.k) (j : Fin p.l) :=
  rho p v ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1

def triple (s u : Nat) : Triple :=
  let get := xof p v (fun b => 8*s+b) 6 s 168
  (get (3*u),get (3*u+1),get (3*u+2))

def ballByte := xof p v (fun b => slot (ballStart p+b)) 2 (streams p+3) 136

variable {p v}
theorem xof_eq {a : Nat → Nat} {c e r t : Nat} {m : Bytes} (h : Squeeze p v a c e r m)
    (rounds : Rounds p v) (bound : ∀ b < c, a b < slots p) (rate : r = 168 ∨ r = 136)
    (one : (padded (BytesToBits m) (8*r)).size / (8*r) = 1)
    (ht : t < c*r) :
    xof p v a c e r t = ((shakeInit r (BytesToBits m)).squeeze (c*r)).1[t]! := by
  let first := keccakF1600 (state p v (a 0) 0)
  have init : shakeInit r (BytesToBits m) = ⟨first,r,0⟩ := by
    rw [SignatureHash.init_eq]
    dsimp only
    rw [one]
    simp only [List.range_one,List.foldl_cons,List.foldl_nil,first,h.input]
    rfl
  have block (b : Nat) (hb : b < c) : rateState p v a c e b = blockState first b := by
    induction b with
    | zero =>
      rw [h.link _ hb, rounds.result _ (bound _ hb)]
      rfl
    | succ b ih =>
      rw [h.link _ hb, rounds.result _ (bound _ hb), blockState, ← ih (by omega),
        rateState, ite_eq_left hb]
  rw [init,squeeze_byte _ _ _ _ rate ht, xof, block _ ((Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr ht)]

theorem squeeze_read (s : ShakeStream) (len i : Nat) :
    (s.squeeze len).1[i]! = (prefixBytes s len)[i]! := by
  have h := congrArg (fun l : List UInt8 => l[i]!) (squeeze_parts s len).1
  rw [Array.getElem!_toList] at h
  simpa only [getElem!_def, getElem?_def, ByteArray.size, ByteArray.getElem_eq_getElem_data] using h

private theorem read_triple (s : ShakeStream) (u len d : Nat) (hd : d < 3) (hn : 3*u+3 ≤ len) :
    (prefixBytes s len)[3*u+d]! = byteAt (tripleAt s u) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction u generalizing s with
  | zero =>
    rw [show 3*0+3+m = m+3 by omega]
    interval_cases d <;> rfl
  | succ u ih =>
    rw [show 3*(u+1)+3+m = (3*u+3+m)+3 by omega,
      show 3*(u+1)+d = (3*u+d)+3 by omega]
    simpa only [prefixBytes, List.getElem!_cons_succ, tripleAt, nextTriple]
      using ih (nextTriple s).2

def matrixInit (p : Params) (v : View) (r : Fin p.k) (j : Fin p.l) :=
  shakeInit 168 (BytesToBits (seed p v r j))

theorem triple_eq (hp : Wide p) (rounds : Rounds p v) (r : Fin p.k) (j : Fin p.l)
    (h : Squeeze p v (fun b => 8*stream p r j+b) 6 (stream p r j) 168 (seed p v r j)) (u : Nat) (hu : u < 336) :
    triple p v (stream p r j) u = tripleAt (matrixInit p v r j) u := by
  have bound : 8*stream p r j+6 ≤ slots p := by
    have := stream_lt p r j
    have cap : 8*(p.k*p.l) ≤ slots p := by rcases hp with rfl|rfl <;> decide
    omega
  have one : (padded (BytesToBits (seed p v r j)) (8*168)).size / (8*168) = 1 := by
    simp only [SignatureHash.padded_size, size_bytesToBits, seed, ByteArray.size_append,
      (lengths p v).2.2.2.1, show ∀ x, (IntegerToBytes x 1).size = 1 by
        intro x; simp [IntegerToBytes, ByteArray.size]]
  have get (d : Nat) (hd : d < 3) :=
    (xof_eq h rounds (fun b hb => by omega) (.inl rfl) one (show 3*u+d < 6*168 by omega)).trans
      ((squeeze_read _ _ _).trans (read_triple _ _ _ _ hd (by omega)))
  exact Prod.ext (get 0 (by decide)) (Prod.ext (get 1 (by decide)) (get 2 (by decide)))

def initial (p : Params) (v : View) := shakeInit 136 (BytesToBits (ct p v))

theorem ball_eq (hp : Wide p) (rounds : Rounds p v)
    (h : Squeeze p v (fun b => slot (ballStart p+b)) 2 (streams p+3) 136 (ct p v)) (u : Nat) (hu : u < 272) :
    ballByte p v u = (prefixBytes (initial p v) 272)[u]! := by
  have one : (padded (BytesToBits (ct p v)) (8*136)).size / (8*136) = 1 := by
    rw [SignatureHash.padded_size, size_bytesToBits, (lengths p v).2.2.2.2.1]
    rcases hp with rfl|rfl <;> decide
  have fit : ∀ b < 2, slot (ballStart p+b) < slots p := by
    intro b hb
    rcases hp with rfl|rfl <;> interval_cases b <;> decide
  exact (xof_eq h rounds fit (.inr rfl) one hu).trans (squeeze_read _ _ _)

end MldsaGkr.Bridge.Sets
