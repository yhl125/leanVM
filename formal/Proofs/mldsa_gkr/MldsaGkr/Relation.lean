import MldsaGkr.Bridge.PositionVerify
import MldsaGkr.Bridge.PhysicalStatement
import MldsaGkr.Schedule
import MldsaGkr.Bridge.Sets.Statement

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

namespace MldsaGkr
open MLDSA.Spec
open Bridge
open Bridge.StatementTree (Digest keccak256 CollisionOn)
open Rows.Parametric (Wide)

abbrev GoodSet (p : Params) (n : Nat) (d : Digest) (g : Sets.Stack (2^depth n)) :=
  17 + depth n ≤ 40 ∧ Sets.PhysicalGood p n d g

def digestOfSet (p : Params) (n : Nat) (rows : Fin n → Sets.Record p) : Digest :=
  Sets.digest p n (Sets.publicRows p n rows)

def digestDecodedSet (p : Params) (n : Nat) (g : Sets.Stack (2^depth n)) : Digest :=
  Sets.digest p n (Sets.rowsOf p n g)

def DecodedInternalAllSet (p : Params) (n : Nat) (g : Sets.Stack (2^depth n)) :=
  ∀ i : Fin (2^depth n),
    let v := Sets.position g i
    (Sets.pk p v).size = p.pkBytes ∧ (Sets.message p v).size = 32 ∧
    (Sets.sig p v).size = p.sigBytes ∧
      p.verifyInternal (Sets.pk p v) (Sets.formatted (Sets.message p v)) (Sets.sig p v) = true

def PublicMatchesAndVerifiesSet (p : Params) (n : Nat) (rows : Fin n → Sets.Record p)
    (g : Sets.Stack (2^depth n)) :=
  (∀ i : Fin (2^depth n), Sets.decoded p (Sets.position g i) = Sets.publicRows p n rows i.val) ∧
  ∀ j : Fin n,
    let sig := Sets.sig p (Sets.position g (Sets.real n j))
    p.verify ⟨(rows j).pk.toArray⟩ (BytesToBits ⟨(rows j).msg.toArray⟩) ByteArray.empty sig = true ∧
    (sig.extract 0 p.challengeBytes).data = (rows j).sigPrefix.toArray

def StatementPathCollisionSet (p : Params) (n : Nat) (rows : Fin n → Sets.Record p)
    (g : Sets.Stack (2^depth n)) :=
  ∃ i, i < 2^depth n ∧ CollisionOn keccak256
    (Sets.statementPath p n (Sets.leaves p n (Sets.rowsOf p n g)) i)
    (Sets.statementPath p n (Sets.leaves p n (Sets.publicRows p n rows)) i)

theorem relation_fips_set (p : Params) (hp : Wide p) (n : Nat) (_hn : 1 ≤ n)
    (cap : 17 + depth n ≤ 40) (rows : Fin n → Sets.Record p) (g : Sets.Stack (2^depth n))
    (hg : GoodSet p n (digestOfSet p n rows) g) :
    (DecodedInternalAllSet p n g ∧ digestDecodedSet p n g = digestOfSet p n rows) ∧
    (PublicMatchesAndVerifiesSet p n rows g ∨ StatementPathCollisionSet p n rows g) := by
  have bound : 2^depth n ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  have verified : DecodedInternalAllSet p n g := by
    intro i
    obtain ⟨pkLen,msgLen,sigLen,_⟩ := Sets.lengths p (Sets.position g i)
    exact ⟨pkLen,msgLen,sigLen,Sets.verify_position hp bound hg.2.products i (hg.2.positions i)⟩
  have eq := (Sets.statement_digest hp hg.2.statement fun i => (hg.2.positions i).rounds).symm
  refine ⟨⟨verified,eq⟩,?_⟩
  rcases Sets.compare p n (a := Sets.rowsOf p n g) (b := Sets.publicRows p n rows) eq with all | coll
  · have ordered (i : Fin (2^depth n)) :
        Sets.decoded p (Sets.position g i) = Sets.publicRows p n rows i.val := by
      simpa only [Sets.rowsOf,Sets.view_at] using all i.val i.isLt
    refine Or.inl ⟨ordered,?_⟩
    intro j
    let i := Sets.real n j
    have rowEq : Sets.decoded p (Sets.position g i) = rows j := by
      simpa only [i,Sets.real,Fin.val_castLE,Sets.publicRows,dite_eq_left j.isLt] using ordered i
    rw [← rowEq]
    refine ⟨?_,rfl⟩
    change p.verify (Sets.pk p (Sets.position g i)) (BytesToBits (Sets.message p (Sets.position g i)))
      ByteArray.empty (Sets.sig p (Sets.position g i)) = true
    simpa [Params.verify,Sets.formatted] using (verified i).2.2.2
  · exact Or.inr coll

theorem relation_fips_every_n_set (p : Params) (hp : Wide p) (n : Nat) (hn : 1 ≤ n)
    (rows : Fin n → Sets.Record p) {g : Sets.Stack (2^depth n)}
    (hg : GoodSet p n (digestOfSet p n rows) g) :
    (DecodedInternalAllSet p n g ∧ digestDecodedSet p n g = digestOfSet p n rows) ∧
    (PublicMatchesAndVerifiesSet p n rows g ∨ StatementPathCollisionSet p n rows g) :=
  relation_fips_set p hp n hn hg.1 rows g hg

end MldsaGkr
