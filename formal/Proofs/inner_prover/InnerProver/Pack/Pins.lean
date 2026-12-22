import InnerProver.Pack.Sampler

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

theorem pair_eq {c : Nat → Bool} {bs : List Bool} (e : (c 11,c 12) = pair bs)
    (b : Nat) (hb : b < 2) : c (11+b) = bs[b]! := by
  obtain ⟨a,u⟩ := Prod.mk.inj e
  interval_cases b
  · exact a
  · exact u

namespace Layout
variable {P : Nat} {g : Records.Stack P} {i : Fin P} {x : Signed} {p : Position} {d : Decoded}

theorem recurrence (h : Layout g i x p d) : Equations g i .challengeRecurrence := by
  rintro r b ⟨hr,hb⟩
  obtain ⟨_,v⟩ := h.values
  let t := r/256
  let k : Fin 256 := ⟨r%256,by omega⟩
  have er : 256*t+k.val = r := by dsimp [t,k]; omega
  have ek := (sb_fields v t k k.isLt).2.2.2
  rw [er] at ek
  dsimp only [Family.pins]
  rw [show (WireSource.bit (columnOffset .sb r (11+b))).read g i = _ from
    h.primary .sb r (11+b) (by change r < 16384; omega) (by change _ < 13; omega)]
  by_cases first : r < 256
  · rw [ite_eq_left first]
    have z : t = 0 := Nat.div_eq_of_lt first
    rw [z,sb_init v] at ek
    obtain ⟨a,u⟩ := Prod.mk.inj ek
    interval_cases b
    · exact a
    · exact u
  · rw [ite_eq_right first,WireSource.read,h.output _ _ (by change _ < 16384; omega)]
    apply pair_eq _ b hb
    let j : Fin 39 := ⟨t-1,by dsimp [t]; omega⟩
    have e := sb_next v j k
    rw [show 256*j.val+k.val = r-256 by dsimp [j,t,k]; omega,show j.val+1 = t by dsimp [j,t]; omega] at e
    exact ek.trans e.symm

theorem pins (h : Layout g i x p d) (f : Family) : Equations g i f := by
  cases f with
  | responseBits => exact h.response
  | highBits => exact h.high
  | matrixCandidate => exact h.candidate_pin
  | matrixCounter => exact h.matrix_count
  | challengeByte => exact h.byte_pin
  | challengeCounter => exact h.challenge_count
  | signBit => exact h.sign_pin
  | challengeRecurrence => exact h.recurrence
  | hintIndex => exact h.index_pin
  | hintEndpoint => exact h.endpoint
  | messagePrefix => exact h.message

end Layout

end MldsaGkr.Prover.Pack
