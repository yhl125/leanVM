import MldsaGkr.Contraction.Sets.SingleProgram
import LeanVM.Guest.Binding
import LeanVM.Protocol.KeccakHash

namespace MldsaGkr.Contraction.Sets
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (BytecodeClaim announcedLayoutAndRate fiatShamirIv verifyDeferred)
open LeanVM.Node (ChildClaims deferredBytes)
open LeanVM.Guest.Binding (length_deferredBytes toWords_inj deferredBytes_inj)

theorem lane_width (l : Lane) (xs : List Bytes) : (lanePreimage l xs).length = 88 := by
  have tag : (label (l.stem ++ "lane/v1")).length = 13 := by rcases l with _|(_|_) <;> rfl
  unfold lanePreimage hash
  simp only [List.length_append, tag, List.length_replicate, List.length_singleton,
    wordBytes_length, digestBytes_length]

theorem public_width (iv da : Digest256) (cs : Claims) (v : BytecodeClaim)
    (h : v.bytecodePoint.length = 25) : (preimage iv cs da v).length = 848 := by
  delta preimage laneDigest hash BytecodeClaim.toWords
  simp only [List.length_append, digestBytes_length, length_deferredBytes, List.length_singleton, h]

/-- The carried point and value are recovered as a whole, including every limb.
Equality of hashes has a separate, explicit collision case. -/
theorem commitments {iv iv' da da' : Digest256} {cs cs' : Claims} {v v' : BytecodeClaim}
    (h : publicDigest iv cs da v = publicDigest iv' cs' da' v') :
    (iv = iv' ∧ hash (cs .xmss).flatten = hash (cs' .xmss).flatten ∧
     hash (cs .sphincs).flatten = hash (cs' .sphincs).flatten ∧
     (∀ l, laneDigest l cs = laneDigest l cs') ∧ da = da' ∧ v = v') ∨
    collision hash (preimage iv cs da v, preimage iv' cs' da' v') := by
  by_cases eq : preimage iv cs da v = preimage iv' cs' da' v'
  · left
    revert eq
    delta preimage laneDigest hash
    intro eq
    obtain ⟨a,q⟩ := List.append_inj eq (by simp [digestBytes_length])
    obtain ⟨b,d⟩ := List.append_inj a (by simp [digestBytes_length])
    obtain ⟨c,z⟩ := List.append_inj b (by simp [digestBytes_length])
    obtain ⟨e,y⟩ := List.append_inj c (by simp [digestBytes_length])
    obtain ⟨f,x⟩ := List.append_inj e (by simp [digestBytes_length])
    obtain ⟨g,s⟩ := List.append_inj f (by simp [digestBytes_length])
    obtain ⟨i,t⟩ := List.append_inj g (by simp [digestBytes_length])
    exact ⟨digestBytes_injective i,t,s,fun l => by
      rcases l with _|(_|_)
      · exact x
      · exact y
      · exact z,
      digestBytes_injective d,toWords_inj (deferredBytes_inj q)⟩
  · exact Or.inr ⟨eq,congrArg digestBytes h⟩

variable {g : Program} {a : Node} {c : Child}

theorem inherited_slot {s : Scheme} (hc : Coverage a s) (member : c ∈ a.children)
    {b : Bytes} (hb : b ∈ c.lists s) : b ∈ region a s ∧ slotOK s b := by
  have h := (hc.inherited c member).1
  revert h
  delta walkChecks
  intro h
  have get : some b ∈ (c.walk s).offsets.map (fun j => (region a s)[j]?) := by
    rw [h]
    exact List.mem_map_of_mem hb
  obtain ⟨j,_,hj⟩ := List.mem_map.mp get
  have mem := List.mem_iff_getElem?.mpr (show ∃ i, (region a s)[i]? = some b from ⟨j,hj⟩)
  exact ⟨mem,hc.slots b mem⟩

def batched (a : Node) :=
  LeanVM.Guest.Batch.batch 25 (a.children.map Child.summary) a.batchHints = some a.deferred

theorem batch_of_child (ok : NodeChecks g a) (member : c ∈ a.children) : batched a := by
  have ne := List.ne_nil_of_mem member
  delta batched
  simpa only [List.isEmpty_iff, ne, ite_false] using ok.reduce

/-- Obligations at every child, independent of which lane, if any, was direct. -/
structure CheckedEdge (g : Program) (a : Node) (c : Child) : Prop where
  image : c.image = g.image
  bound : CommonImage c.image
  iv : a.iv = commonIV
  layout : announcedLayoutAndRate c.image.bytecode c.proof = some (c.layout,c.rate)
  shape : c.layout.logBytecode = 21 ∧ 16 ≤ c.layout.stackLog ∧ c.layout.stackLog ≤ 30 ∧
    1 ≤ c.rate ∧ c.rate ≤ 4
  walk : ∀ s, walkChecks (region a s) (c.walk s).offsets (c.lists s) ∧
    ((c.walk s).gap = true → (c.walk s).offsets.Pairwise (· < ·))
  slots : ∀ s b, b ∈ c.lists s → b ∈ region a s ∧ slotOK s b
  statementEq : c.summary.publicInput = childInput commonIV c
  fresh : c.summary.freshClaim.bytecodePoint.length = 25
  carried : c.summary.carriedClaim.bytecodePoint.length = 25
  verify : verifyDeferred c.image.bytecode commonIV (childInput commonIV c)
    c.summary.freshClaim c.proof = true
  reduce : batched a

theorem edge_checks (bound : CommonImage g.image) (ok : NodeChecks g a) (member : c ∈ a.children) :
    CheckedEdge g a c := by
  have e := ok.children c member
  have iv := ok.iv.trans bound.iv
  have pub : c.summary.publicInput = childInput commonIV c := e.statementEq.trans (by rw [iv])
  exact ⟨e.same,e.same.symm ▸ bound,iv,by rw [e.same]; exact e.shape,
    ⟨e.code,e.stack.1,e.stack.2,e.rate⟩,fun s => (ok.cover s).inherited c member,
    fun s _ hb => inherited_slot (ok.cover s) member hb,pub,e.fresh,e.carried,
    by rw [e.same,← pub,← iv]; exact e.sub, batch_of_child ok member⟩

theorem cross_image (member : c ∈ a.children) (diff : c.image ≠ g.image) :
    ¬verifyNode g original a := fun h => diff (h.2.children c member).same

theorem wrong_version_or_iv (bound : CommonImage g.image) (member : c ∈ a.children)
    (diff : c.image.version ≠ 11 ∨ fiatShamirIv c.image.bytecode ≠ commonIV) :
    ¬verifyNode g original a := by
  apply cross_image member
  intro h
  rw [h] at diff
  exact diff.elim (· bound.version) (· bound.iv)

/-- The batch consumes fresh then carried at each position, even for repeated children. -/
theorem ordered_children (a : Node) (x : E) :
    let cs := a.children.map Child.summary
    LeanVM.Guest.Batch.batchedClaim cs (LeanVM.Guest.Batch.lambdaPowers x cs.length) =
      LeanVM.Protocol.Verifier.sumE (List.zipWith (fun c i =>
        x^(2*i) * c.freshClaim.bytecodeValue + x^(2*i+1) * c.carriedClaim.bytecodeValue)
        cs (List.range cs.length)) := by
  delta LeanVM.Guest.Batch.batchedClaim LeanVM.Guest.Batch.lambdaPowers
  simp only [List.zipWith_map_right]

theorem ordered_points (a : Node) (x : E) (point : List E) :
    let cs := a.children.map Child.summary
    LeanVM.Guest.Batch.batchedBytecodeWeight cs (LeanVM.Guest.Batch.lambdaPowers x cs.length) point =
      LeanVM.Protocol.Verifier.sumE (List.zipWith (fun c i =>
        x^(2*i) * LeanVM.Protocol.Verifier.eqEval c.freshClaim.bytecodePoint point +
        x^(2*i+1) * LeanVM.Protocol.Verifier.eqEval c.carriedClaim.bytecodePoint point)
        cs (List.range cs.length)) := by
  delta LeanVM.Guest.Batch.batchedBytecodeWeight LeanVM.Guest.Batch.lambdaPowers
  simp only [List.zipWith_map_right]

end MldsaGkr.Contraction.Sets
