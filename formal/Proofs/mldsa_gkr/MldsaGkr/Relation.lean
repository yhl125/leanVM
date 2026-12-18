import MldsaGkr.Bridge.PositionVerify
import MldsaGkr.Bridge.PhysicalStatement
import MldsaGkr.Schedule

/-! A satisfying witness for the batch relation yields decoded signatures accepted by the FIPS verifier, or a statement-tree collision. -/

namespace MldsaGkr
open Bridge Bridge.Records Bridge.StatementTree Bridge.BatchConclusion MLDSA.Spec

abbrev shape (n : Nat) : Shape := ⟨n⟩

theorem header_of_tag {n : Nat} (htag : 40 + depth n ≤ 64) : Hdr n (depth n) := by
  have cap : 2^depth n ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by lia)
  rw [show 2^depth n = (shape n).size from Shape.pow_depth _] at cap
  have hn : n < 2^32 := by have := Shape.count_le (shape n); change n ≤ _ at this; lia
  have eq := Nat.shiftLeft_add_eq_or_of_lt hn (depth n)
  rw [Nat.shiftLeft_eq] at eq
  unfold Hdr
  rw [Nat.add_comm,eq,Nat.or_comm]

abbrev sized (n : Nat) (g : Stack (2^depth n)) : Stack (shape n).size :=
  reindex (Shape.pow_depth (shape n)).symm g

def digestOf (n : Nat) (rows : Fin n → Record) : Digest :=
  digest keccak256 (shape n) (verifierRows (shape n) rows)

abbrev Good (n : Nat) (d : Digest) (g : Stack (2^depth n)) :=
  40 + depth n ≤ 64 ∧ InnerRelation.PhysicalGood (shape n) d (sized n g)

theorem good_on_tag {n} (tag : 40 + depth n ≤ 64) (d g) :
    Good n d g = InnerRelation.PhysicalGood (shape n) d (sized n g) := by
  exact propext (and_iff_right tag)

def DecodedInternalAll (n : Nat) (g : Stack (2^depth n)) :=
  ∀ i : Fin (shape n).size,
    let a := sized n g
    (readField a i .pk).size = 1312 ∧ (readField a i .msg).size = 32 ∧
      (readField a i .sig).size = 2420 ∧
      verifyInternal (readField a i .pk)
        (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1) ++ BytesToBits (readField a i .msg))
        (readField a i .sig) = true

def digestDecoded (n : Nat) (g : Stack (2^depth n)) : Digest :=
  digest keccak256 (shape n) (decodedRows (shape n) (sized n g))

def PublicMatchesAndVerifies (n : Nat) (rows : Fin n → Record) (g : Stack (2^depth n)) :=
  let a := sized n g
  let sh := shape n
  (∀ i : Fin sh.size, decoded sh a i = verifierRows sh rows i.val) ∧
    ∀ j : Fin n,
      let sig := readField a (realPosition sh j) .sig
      verify ⟨(rows j).pk.toArray⟩ (BytesToBits ⟨(rows j).msg.toArray⟩) ByteArray.empty sig = true ∧
        (sig.extract 0 32).data = (rows j).sigPrefix.toArray

def StatementPathCollision (n : Nat) (rows : Fin n → Record) (g : Stack (2^depth n)) :=
  let sh := shape n
  ∃ i, i < sh.size ∧ CollisionOn keccak256
    (statementPath keccak256 sh (leaves sh (decodedRows sh (sized n g))) i)
    (statementPath keccak256 sh (leaves sh (verifierRows sh rows)) i)

attribute [local irreducible] readField in
theorem relation_fips (n : Nat) (_hn : 1 ≤ n) (htag : 40 + depth n ≤ 64)
    (rows : Fin n → Record) (g : Stack (2 ^ depth n)) (hg : Good n (digestOf n rows) g) :
    (DecodedInternalAll n g ∧ digestDecoded n g = digestOf n rows) ∧
    (PublicMatchesAndVerifies n rows g ∨ StatementPathCollision n rows g) := by
  have cap : (shape n).size ≤ 2^24 := by
    rw [← Shape.pow_depth]
    exact Nat.pow_le_pow_right (by decide) (show depth n ≤ 24 by lia)
  let sh := shape n
  let a := sized n g
  have verified : DecodedInternalAll n g := by
    intro i
    obtain ⟨pkLen, msgLen, sigLen⟩ := raw_lengths a i
    exact ⟨pkLen, msgLen, sigLen, PositionVerify.verify_internal_of_rows cap hg.2 i⟩
  obtain ⟨leaf, heap, digestLane⟩ := PhysicalKeccak.statement_wiring hg.2.keccak
  have eq := (PhysicalStatement.digest_of_wiring sh a cap _ _ leaf heap digestLane).symm
  refine ⟨⟨verified, eq⟩, ?_⟩
  rcases equal_or_collision_bound sh sh cap cap a rows eq with ⟨_, ordered⟩ | ⟨i, hi, _, collision⟩
  · refine Or.inl ⟨ordered, ?_⟩
    intro j
    let i := realPosition sh j
    have rowEq : decoded sh a i = rows j := by
      simpa only [i, realPosition, Fin.val_castLE, verifierRows,
        dite_eq_left (show j.val < sh.val from j.isLt)] using
        ordered i
    rw [← rowEq]
    have h := verified i
    exact ⟨(verify_empty_ctx (readField a i .pk) (readField a i .msg) h.2.1
      (readField a i .sig)).trans h.2.2.2, rfl⟩
  · exact Or.inr ⟨i, hi, collision⟩

#print axioms relation_fips

theorem relation_fips_every_n (n : Nat) (hn : 1 ≤ n) (rows : Fin n → Record)
    {g : Stack (2 ^ depth n)} (hg : Good n (digestOf n rows) g) :
    (DecodedInternalAll n g ∧ digestDecoded n g = digestOf n rows) ∧
    (PublicMatchesAndVerifies n rows g ∨ StatementPathCollision n rows g) :=
  relation_fips n hn hg.1 rows g hg

end MldsaGkr
