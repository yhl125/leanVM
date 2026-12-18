module

public import MLDSA.Spec.Sampling

@[expose] public section
namespace MldsaGkr.Bridge.RejectionPrefix
open MLDSA.Spec

def nextTriple (s : ShakeStream) : (UInt8 × UInt8 × UInt8) × ShakeStream :=
  let (b0, s) := s.next
  let (b1, s) := s.next
  let (b2, s) := s.next
  ((b0, b1, b2), s)

def triples (s : ShakeStream) : Nat → List (UInt8 × UInt8 × UInt8)
  | 0 => []
  | count + 1 =>
    let (b, rest) := nextTriple s
    b :: triples rest count

def decode (b : UInt8 × UInt8 × UInt8) : Option Zq :=
  CoeffFromThreeBytes b.1 b.2.1 b.2.2

def acceptedPrefix (s : ShakeStream) (count : Nat) : List Zq :=
  (triples s count).filterMap decode

private theorem sample_step (s : ShakeStream) (acc : Array Zq) (h : acc.size < n) :
    rejectionSample s acc = match decode (nextTriple s).1 with
      | none => rejectionSample (nextTriple s).2 acc
      | some a => rejectionSample (nextTriple s).2 (acc.push a) := by
  rw [rejectionSample.eq_1]
  cases candidate : decode (nextTriple s).1 <;>
    simp_all [Nat.not_le.mpr h, nextTriple, decode]

private theorem sample_fill (s : ShakeStream) (count : Nat) (acc : Array Zq)
    (enough : n - acc.size ≤ (acceptedPrefix s count).length) :
    rejectionSample s acc = (acc.toList ++ (acceptedPrefix s count).take (n - acc.size)).toArray := by
  by_cases full : n ≤ acc.size
  · rw [rejectionSample.eq_1]
    simp [full, Nat.sub_eq_zero_of_le full]
  · cases count with
    | zero =>
      simp [acceptedPrefix, triples] at enough
      lia
    | succ count =>
      simp only [acceptedPrefix, triples, List.filterMap_cons] at enough ⊢
      rw [sample_step s acc (by lia)]
      cases candidate : decode (nextTriple s).1 with
      | none =>
        simp only [candidate] at enough
        exact sample_fill _ count acc enough
      | some a =>
        simp only [candidate] at enough
        have slots : n - acc.size = (n - (acc.push a).size) + 1 := by
          simp only [Array.size_push]
          lia
        rw [slots, List.take_succ_cons]
        simpa [acceptedPrefix, List.append_assoc] using sample_fill (nextTriple s).2 count (acc.push a) (by
          simp only [Array.size_push, acceptedPrefix]
          simp only [List.length_cons] at enough
          lia)
termination_by count

/-- A sufficient finite prefix determines the result of ML-DSA specification's unbounded loop. -/
theorem rejection_prefix (s : ShakeStream) (count : Nat)
    (enough : n ≤ (acceptedPrefix s count).length) :
    rejectionSample s #[] = ((acceptedPrefix s count).take n).toArray := by
  simpa using sample_fill s count #[] (by simpa using enough)

def matrixStream (ρ : Bytes) (r j : Fin 4) : ShakeStream :=
  shakeInit 168 (BytesToBits (ρ ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1))

theorem rejNTTPoly_prefix (ρ : Bytes) (_hρ : ρ.size = 32) (r j : Fin 4)
    (enough : n ≤ (acceptedPrefix (matrixStream ρ r j) 336).length) (f : Fin n) :
    (RejNTTPoly (ρ ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1)).get f =
      (acceptedPrefix (matrixStream ρ r j) 336)[f.val]'(Nat.lt_of_lt_of_le f.isLt enough) := by
  change (Vector.ofFn fun i : Fin n => (rejectionSample (matrixStream ρ r j) #[])[i.val]!)[f.val] = _
  simp only [Vector.getElem_ofFn, rejection_prefix _ 336 enough]
  rw [getElem!_pos _ _ (by simp [Nat.min_eq_left enough])]
  simp

end MldsaGkr.Bridge.RejectionPrefix
