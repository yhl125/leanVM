import MldsaGkr.Bridge.SignatureHash.Encoding
import MldsaGkr.Bridge.Frame

namespace MldsaGkr.Bridge.SignatureHash
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Rows

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

/-- The first eight terminal-16 lanes hash the decoded RAW_PK. -/
theorem tr_eq (tr : TrWiring stack i) :
    trBytes stack i = SHAKE256 (record stack i .pk) 64 :=
  chain_hash stack i tr _ (by decide) (trSize stack i) (by decide) (trData stack i)

/-- Terminal 17, both as a byte hash and as the bit-string call in the ML-DSA specification verify frame. -/
theorem mu_eq (tr : TrWiring stack i) (mu : MuWiring stack i) (messagePrefix : MessagePrefix stack i) :
    let pkHash := SHAKE256 (record stack i .pk) 64
    let msg := record stack i .msg
    muBytes stack i = SHAKE256 (pkHash ++ zeros ++ msg) 64 ∧
    muBytes stack i = SHAKE256Bits (BytesToBits pkHash ++ (BytesToBits zeros ++ BytesToBits msg)) 64 := by
  have h := chain_hash stack i mu _ (by decide) (muSize stack i) (len := 64) (by decide)
    (muData stack i messagePrefix)
  rw [tr_eq stack i tr] at h
  exact ⟨h, by simpa only [bits_append, Array.append_assoc] using h⟩

private theorem prefix_eq : (record stack i .sig).extract 0 32 =
    firstBytes (challengeTerminal stack i) 32 := by
  have hs : (record stack i .sig).size = 2420 := record_size stack i .sig
  have len : ((record stack i .sig).extract 0 32).size = 32 := by simp [ByteArray.size_extract, hs]
  apply bytesToBits_injective (by rw [len, firstBytes_size])
  intro t ht
  rw [len] at ht
  rw [bytesToBits_extract _ 0 32 t (by lia) ht, firstBytes_bits _ _ _ ht]
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [record_bit stack i .sig t (by change t < 8*2420; lia)]
  rw [getElem!_pos (challengeTerminal stack i) (t/64) (by lia)]
  simp [challengeTerminal, show t/64 < 4 by lia, rawWord, Records.Field.base]

/-- The terminal-18 exception binds the decoded signature prefix to the ML-DSA specification digest. -/
theorem challenge_eq_prefix (tr : TrWiring stack i) (mu : MuWiring stack i) (messagePrefix : MessagePrefix stack i)
    (ch : ChallengeWiring stack i) (highBits : HighBits stack i) :
    let pkHash := SHAKE256 (record stack i .pk) 64
    let msg := record stack i .msg
    let digest := SHAKE256Bits (BytesToBits pkHash ++ (BytesToBits zeros ++ BytesToBits msg)) 64
    (record stack i .sig).extract 0 32 =
      SHAKE256 (digest ++ w1Encode (rdCoefficients (rdDigits (rdRows stack i)))) 32 := by
  have h := chain_hash stack i ch _ (by decide) (challengeSize stack i) (len := 32) (by decide)
    (challengeData stack i)
  rw [w1_eq stack i ch highBits, (mu_eq stack i tr mu messagePrefix).2] at h
  exact (prefix_eq stack i).trans h

end MldsaGkr.Bridge.SignatureHash
