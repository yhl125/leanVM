import MldsaGkr.Security128.Sets.Splice
import MldsaGkr.Security128.Image
import LeanVM.Protocol.EndToEnd.Front.LayoutInstance

namespace MldsaGkr.Security128.Sets

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Batch
open LeanVM.Protocol.EndToEnd.Front (length_bytecodeWords bytecodeWords_injective)
open MldsaGkr.Contraction.Sets

/-- Check the IV in transmission order, independently of the word representation. -/
theorem common_iv : digestBytes commonIV =
    [0xc4,0xe0,0x82,0x51,0x58,0x93,0xbd,0xc2,0xb5,0xe4,0xdc,0x1f,0xda,0x91,0xba,0xff,
     0xe3,0x48,0x58,0x0b,0x9d,0x57,0x29,0x2b,0xef,0x7e,0x98,0x1d,0x9e,0xd5,0xf9,0x58] := by
  decide +kernel

/-- Identification of the complete padded program and public input, before verification. -/
structure CommonStatement (im : Image) (a : Node) (prog : LeanIsaProgram)
    (input : PublicInput) : Prop where
  bound : CommonImage im
  words : bytecodeWords prog = im.bytecode
  point : a.deferred.bytecodePoint.length = 25
  digest : publicInputDigest input = publicDigest commonIV a.declared a.da a.deferred

variable {g : Program} {a : Node} {im : Image} {prog : LeanIsaProgram} {input : PublicInput}

theorem node_statement (h : CommonImage g.image) (ok : NodeChecks g a)
    (words : bytecodeWords prog = g.image.bytecode) (pub : publicInputDigest input = a.publicInput) :
    CommonStatement g.image a prog input :=
  ⟨h,words,ok.point,by rw [pub,ok.statementEq,ok.iv,h.iv]⟩

theorem program_facts (s : CommonStatement im a prog input) :
    im.version = 11 ∧ im.instructions = 1335340 ∧ im.padded = 2^21 ∧ prog.logSize = 21 ∧
    (bytecodeWords prog).length = 2^25 ∧ Nat.log2 (bytecodeWords prog).length = 25 ∧
    keccak256 im.serialized = privateDigest ∧ fiatShamirIv (bytecodeWords prog) = commonIV ∧
    (preimage commonIV a.declared a.da a.deferred).length = 848 ∧
    ∀ p, bytecodeWords p = im.bytecode → p = prog := by
  have size := (congrArg List.length s.words).trans s.bound.size
  have pow := (length_bytecodeWords prog).symm.trans size
  have log := Nat.pow_right_injective (le_refl 2) pow
  exact ⟨s.bound.version,s.bound.used,s.bound.padding,by omega,size,
    by rw [s.words,image_log s.bound],s.bound.privateImage,by rw [s.words,s.bound.iv],
    public_width _ _ _ _ s.point,fun _ eq => bytecodeWords_injective (eq.trans s.words.symm)⟩

theorem ordered_slots (a : Node) (x : E) (q : List E) :
    let cs := a.children.map Child.summary
    cellsBeforeChallenge cs = padToRate [gpow cs.length] ++ cs.flatMap (fun c =>
      padToRate (digestCells c.publicInput ++
        (c.freshClaim.bytecodePoint ++ [c.freshClaim.bytecodeValue]) ++
        (c.carriedClaim.bytecodePoint ++ [c.carriedClaim.bytecodeValue]))) ∧
    batchedClaim cs (lambdaPowers x cs.length) =
      sumE (List.zipWith (fun c i =>
        x^(2*i) * c.freshClaim.bytecodeValue + x^(2*i+1) * c.carriedClaim.bytecodeValue)
        cs (List.range cs.length)) ∧
    batchedBytecodeWeight cs (lambdaPowers x cs.length) q =
      sumE (List.zipWith (fun c i =>
        x^(2*i) * eqEval c.freshClaim.bytecodePoint q +
        x^(2*i+1) * eqEval c.carriedClaim.bytecodePoint q) cs (List.range cs.length)) :=
  ⟨(Security128.ordered_slots _ x).1, ordered_children a x, ordered_points a x q⟩

theorem leaf_point (ok : NodeChecks g a) (leaf : a.children = []) :
    a.deferred.bytecodePoint = List.replicate 25 0 := by
  simpa only [List.isEmpty_iff, leaf, ite_true] using ok.reduce

theorem batch_output (h : CommonImage g.image) (ok : NodeChecks g a) (ne : a.children ≠ []) :
    batch (Nat.log2 g.image.bytecode.length) (a.children.map Child.summary) a.batchHints =
      some a.deferred := by
  rw [image_log h]
  simpa only [List.isEmpty_iff, ne, ite_false] using ok.reduce

/-- A merge sends exactly the same ordered stream over any permutation.
A false operand in this list gives the event charged in the splice experiment. -/
theorem node_splice (h : CommonImage g.image) (ok : NodeChecks g a) (ne : a.children ≠ [])
    {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState) :
    let bc := g.image.bytecode
    let cs := a.children.map Child.summary
    let proof := B1.streamBytes (batchingStream cs a.batchHints)
    runBatching π (nodeBatchingProgram (BytecodeClaim.Holds bc) bc cs) proof =
      runBatching π (boundedBatchingProgram 17 bc) proof ∧
    (¬ (∀ c ∈ a.children, c.summary.freshClaim.Holds bc ∧ c.summary.carriedClaim.Holds bc) →
      StreamChildClaimFalse bc 17 proof) := by
  have shape := (batch_eq_some_iff.mp (batch_output h ok ne)).1.2.2
  have n := (child_bounds ok).2.1
  refine ⟨runBatching_node_eq_bounded π (M := 17) (by decide) n shape _,fun bad =>
    ⟨_,n,shape,?_,fun all => bad fun c hc => all c.summary (List.mem_map_of_mem hc)⟩⟩
  rw [batchingStream_split]
  delta B1.streamBytes
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem stream_output (h : CommonImage g.image) (ok : NodeChecks g a) (ne : a.children ≠ []) :
    Id.run (runProofWithHash keccak256 keccakF1600 (boundedBatchingProgram 17 g.image.bytecode)
      batchSeed (B1.streamBytes (batchingStream (a.children.map Child.summary) a.batchHints))) =
      true ↔ a.deferred.Holds g.image.bytecode := by
  obtain ⟨checks,core⟩ := batch_eq_some_iff.mp (batch_output h ok ne)
  rw [runProof_batchAny (M := 17) (by decide) (child_bounds ok).2.1 checks.2.2 checks.2.1]
  simp only [core, Option.some.injEq, exists_eq_left']

theorem stream_children (h : CommonImage g.image) (ok : NodeChecks g a) (ne : a.children ≠ [])
    (root : finalCheck g a) :
    (∀ c ∈ a.children, c.summary.freshClaim.Holds g.image.bytecode ∧
      c.summary.carriedClaim.Holds g.image.bytecode) ∨
      BatchBad g.image.bytecode (a.children.map Child.summary) a.batchHints := by
  obtain ⟨checks,core⟩ := batch_eq_some_iff.mp (batch_output h ok ne)
  exact (batch_sound core root.2.2 checks.2.2).imp_left fun all c hc =>
    all c.summary (List.mem_map_of_mem hc)

end MldsaGkr.Security128.Sets
