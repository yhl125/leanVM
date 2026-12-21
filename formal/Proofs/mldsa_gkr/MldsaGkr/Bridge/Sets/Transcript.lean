import MldsaGkr.Bridge.Sets.Decode

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec Rows.Parametric MLDSA.Lemmas.ZEncoding
open SignatureHash (firstBytes padded padded_size)

variable (p : Params) (v : View)

def formatted (m : Bytes) :=
  BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1) ++ BytesToBits m

def tr := firstBytes (terminal p v (streams p)) 64
def mu := firstBytes (terminal p v (streams p+1)) 64
def challengeEnd := prev p v (trCount p+1) (chCount p)

structure Transcript : Prop where
  key : Chain p v 0 (trCount p) (shakeMix 136 (BytesToBits (pk p v)))
    (terminal p v (streams p))
  format : muTail p v = IntegerToBytes 0 1 ++ IntegerToBytes 0 1 ++ message p v
  msg : Chain p v (trCount p) 1 (shakeMix 136 (BytesToBits (tr p v ++ muTail p v)))
    (terminal p v (streams p+1))
  hash : ∀ b < chCount p, state p v (SignatureHash.slot (trCount p+1+b)) 0 =
    shakeMix 136 (BytesToBits (mu p v ++ high p v)) (prev p v (trCount p+1) b) b
  check : ct p v = firstBytes (challengeEnd p v) p.challengeBytes
  rest : ∀ l : Fin 25, p.challengeBytes ≤ 8*l.val →
    (challengeEnd p v)[l.val] = (terminal p v (streams p+2))[l.val]

variable {p v}

theorem key_hash (hp : Wide p) (rounds : Rounds p v) (h : Transcript p v) :
    tr p v = SHAKE256 (pk p v) 64 := by
  unfold tr
  apply shake_chain h.key rounds hp _ _ (by decide)
  · rcases hp with rfl|rfl <;> decide
  · rw [padded_size,size_bytesToBits,(lengths p v).1]
    rcases hp with rfl|rfl <;> decide

theorem message_hash (hp : Wide p) (rounds : Rounds p v) (h : Transcript p v) :
    mu p v = SHAKE256Bits (BytesToBits (SHAKE256 (pk p v) 64) ++ formatted (message p v)) 64 := by
  have trSize : (tr p v).size = 64 := by unfold tr; simp
  have tailSize : (muTail p v).size = 34 := by unfold muTail; simp [raw]
  have eq : mu p v = SHAKE256 (tr p v ++ muTail p v) 64 := by
    unfold mu
    apply shake_chain h.msg rounds hp _ _ (by decide)
    · rcases hp with rfl|rfl <;> decide
    · rw [padded_size,size_bytesToBits,ByteArray.size_append,trSize,tailSize]
  rw [eq,key_hash hp rounds h,h.format,SHAKE256,SignatureHash.bits_append,
    SignatureHash.bits_append (IntegerToBytes 0 1 ++ _)]
  rfl

theorem signature_hash (hp : Wide p) (rounds : Rounds p v) (h : Transcript p v)
    (pins : RecordPins p v) :
    ct p v = SHAKE256 (SHAKE256Bits
      (BytesToBits (SHAKE256 (pk p v) 64) ++ formatted (message p v)) 64 ++
      p.w1Encode (digits p v)) p.challengeBytes := by
  have chain : Chain p v (trCount p+1) (chCount p) (shakeMix 136 (BytesToBits (mu p v ++ high p v)))
      (challengeEnd p v) := ⟨h.hash,rfl⟩
  rw [← message_hash hp rounds h, ← high_encode hp pins,h.check]
  apply shake_chain chain rounds hp
  · rcases hp with rfl|rfl <;> decide
  · have muSize : (mu p v).size = 64 := by unfold mu; simp
    have size : (high p v).size = p.w1Bytes := by unfold high; simp [raw]
    rw [padded_size,size_bytesToBits,ByteArray.size_append,muSize,size]
    rcases hp with rfl|rfl <;> decide
  · rcases hp with rfl|rfl <;> decide

end MldsaGkr.Bridge.Sets
