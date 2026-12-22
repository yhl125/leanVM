import InnerProver.Sponge.Dispatch

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge Bridge.StatementTree Bridge.PhysicalKeccak

theorem ready_rows {n : Nat} {b : Batch n} {g : Records.Stack (shape n).size} {heap : Array Digest}
    (h : Ready b g heap) : decodedRows (shape n) g = publicRows b := by
  funext i
  rw [public_row,decodedRows]
  split
  · next hi =>
    obtain ⟨d,p⟩ := (h i (by rw [size_eq];exact hi)).localData
    exact decoded_eq (i:=⟨i,hi⟩) p.raw
  · next hi =>
    have le : n ≤ (shape n).size := Shape.count_le (shape n)
    rw [row,dite_eq_right (by omega),signed_dummy]

theorem header_lanes (r : Nat → UInt64) (l : Fin 4) :
    r (tw 21 l.val) = StatementHeap.packLE (fun j => (digestAt r 21)[8*l.val+j]!) := by
  rw [← pack_byte (r (tw 21 l.val))]
  apply Bridge.StatementLeaf.pack_congr
  intro j hj
  rw [getElem!_pos _ _ (by omega)]
  simp only [digestAt,StatementHeap.digestBytes,Vector.getElem_ofFn,
    show (8*l.val+j)/8=l.val by omega,show (8*l.val+j)%8=j by omega]

theorem ready_equations {n : Nat} {b : Batch n} {g : Records.Stack (shape n).size}
    {heap : Array Digest} (hi : n ≤ 2^24) (h : Ready b g heap) :
    Equations (shape n) g (statement b) := by
  have cap : (shape n).size ≤ 2^24 :=
    Nat.max_le.mpr ⟨by decide,Nat.nextPowerOfTwo_le hi ⟨24,rfl⟩⟩
  let D := digestAt (readWord (shape n) g 0) 21
  have eqs : Equations (shape n) g D :=
    banks_to_equations _ _ D (dispatch h cap) (header_lanes _)
  obtain ⟨leaves,nodes,lanes⟩ := statement_wiring eqs
  have hd := PhysicalStatement.digest_of_wiring _ _ cap D _ leaves nodes lanes
  rw [ready_rows h] at hd
  change D = statement b at hd
  exact hd ▸ eqs

/-- The Keccak projection of every executable result, including all its padding positions.
    The output guard itself establishes the four challenge destinations. -/
theorem sponge_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (b : Batch n) :
    ∀ g ∈ buildStack n b, Equations (shape n) (sized n g) (statement b) := by
  intro g hg
  change buildStack n b = some g at hg
  rw [build_eq n lo hi] at hg
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hg
  exact ready_equations (heap:=(fill n a).2) hi (final_row (placed ha))

/-- There is no failure between packing all required rows and producing the wired stack. -/
theorem sponge_success_iff (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (b : Batch n) :
    (∃ g, buildStack n b = some g ∧ Equations (shape n) (sized n g) (statement b)) ↔
      (∀ i, ∃ w, pack (b i) = some w) ∧ (n < 2^depth n → ∃ w, pack padding = some w) := by
  constructor
  · rintro ⟨g,hg,_⟩
    rw [build_eq n lo hi] at hg
    obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp hg
    have p := (collect_iff b).mp ⟨a,ha⟩
    constructor
    · intro i
      have le : n ≤ size n := by rw [size_eq];exact Shape.count_le (shape n)
      simpa only [row,dite_eq_left i.isLt] using p i.val (by omega)
    · intro lt
      simpa only [row,dite_eq_right (lt_irrefl n)] using p n lt
  · rintro ⟨real,pad⟩
    have p : Packable b := by
      intro i hi
      unfold row
      split
      · exact real _
      · exact pad (lt_of_le_of_lt (Nat.le_of_not_lt (by assumption)) hi)
    obtain ⟨a,ha⟩ := (collect_iff b).mpr p
    have ret : buildStack n b = some (transpose n (fill n a)) := by rw [build_eq n lo hi,ha]; rfl
    exact ⟨_,ret,sponge_complete n lo hi b _ ret⟩

-- InnerProver.Root.Canonical.reindex_back, without the commitment imports.
private theorem reindex_back {P Q : Nat} (e : P = Q) (g : Records.Stack P) :
    BatchConclusion.reindex e (BatchConclusion.reindex e.symm g) = g := by
  subst Q
  rfl

/-- Exact join with the other seven PhysicalGood fields on the same returned stack. -/
theorem hstack_iff (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (b : Batch n) :
    Hstack n b ↔ ∃ g, buildStack n b = some g ∧
      InnerRelation.BFTables g ∧ InnerRelation.PWTable g ∧
      (∀ i t, ConstraintWiring.CubeRows g i t) ∧ (∀ i f, ConstraintWiring.Equations g i f) ∧
      PhysicalProducts.words g .xa = PhysicalProducts.words g .ah ∧
      PhysicalProducts.words g .sc = PhysicalProducts.words g .sj ∧
      PhysicalProducts.words g .hd = PhysicalProducts.words g .rd := by
  have cap : 2^depth n ≤ 2^24 :=
    (size_eq n).trans_le (Nat.max_le.mpr ⟨by decide,Nat.nextPowerOfTwo_le hi ⟨24,rfl⟩⟩)
  have hd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap
  have same (g : WordStack n) : BatchConclusion.reindex (shape n).pow_depth (sized n g) = g :=
    reindex_back _ g
  constructor
  · rintro ⟨g,hg,_,bf,pw,cubes,pins,ma,ba,ht,_⟩
    rw [same g] at bf pw cubes pins ma ba ht
    exact ⟨g,hg,bf,pw,cubes,pins,ma,ba,ht⟩
  · rintro ⟨g,hg,bf,pw,cubes,pins,ma,ba,ht⟩
    rw [← same g] at bf pw cubes pins ma ba ht
    exact ⟨g,hg,by omega,bf,pw,cubes,pins,ma,ba,ht,sponge_complete n lo hi b g hg⟩

end MldsaGkr.Prover.Sponge
