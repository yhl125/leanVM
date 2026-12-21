import MldsaGkr.Contraction.Sets.Inner
import Spec.Guest.Node

namespace MldsaGkr.Contraction.Sets
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (BytecodeClaim Layout announcedLayoutAndRate fiatShamirIv verifyDeferred)
open LeanVM.Node (ChildClaims BatchingHints deferredBytes)

set_option genSizeOf false
set_option genInjectivity false

/-- Low lane first. Only the bytecode IV enters the statement. -/
def commonIV : Digest256 :=
  #v[0xc2bd93585182e0c4, 0xffba91da1fdce4b5, 0x2b29579d0b5848e3, 0x58f9d59e1d987eef]

def privateDigest : Digest256 :=
  #v[0xb16c608577e9cde4, 0xa89d3110701d9c87, 0x4a997618609b65db, 0x1b3d17da63fa68bc]

structure Image where
  version : Nat
  instructions : Nat
  padded : Nat
  serialized : Bytes
  bytecode : List K

structure CommonImage (im : Image) : Prop where
  version : im.version = 11
  used : im.instructions = 1335340
  padding : im.padded = 2^21
  size : im.bytecode.length = 2^25
  privateImage : keccak256 im.serialized = privateDigest
  iv : fiatShamirIv im.bytecode = commonIV

set_option genCtorIdx false in
inductive Scheme
  | xmss
  | sphincs
  | ml (lane : Lane)

abbrev Claims := Scheme → List Bytes

def lanes : List Lane := [.ml44, .wide .dsa65, .wide .dsa87]
def schemes : List Scheme := [.xmss, .sphincs] ++ lanes.map Scheme.ml

structure Child where
  image : Image
  lists : Claims
  walk : Scheme → Walk
  da : Digest256
  proof : Bytes
  layout : Layout
  rate : Nat
  summary : ChildClaims

structure Node where
  iv : Digest256
  tag : UInt8
  rawML : Lane → Nat
  direct : Option (Lane × Direct E)
  stockX : List Bytes
  stockS : List Bytes
  stockProofs : Bytes
  declared : Claims
  duplicates : Claims
  rawOffsets : Scheme → List Nat
  children : List Child
  ownDA : Option Digest256
  da : Digest256
  batchHints : BatchingHints
  deferred : BytecodeClaim
  publicInput : Digest256

structure Program where
  image : Image
  inner : Inner
  stock : List Bytes → List Bytes → Bytes → Prop
  checkDA : Node → Prop
  canonicalStock : Claims → Prop

def publish (l : Lane) (row : Bytes) :=
  let k := LeafFamily.Sets.keySize l
  hash (row.take k) ++ (row.drop k).take 32 ++ List.replicate 16 0

theorem publish44 (row : Bytes) : publish .ml44 row = Contraction.publish hash row := rfl

def selected (a : Node) (l : Lane) : Option (Direct E) :=
  a.direct.bind fun (t,d) => if l.tag = t.tag then some d else none

def directClaims (a : Node) : Claims
  | .xmss => a.stockX
  | .sphincs => a.stockS
  | .ml l => ((selected a l).toList.flatMap Direct.records).map (publish l)

def region (a : Node) (s : Scheme) := a.declared s ++ a.duplicates s

def writes (a : Node) (s : Scheme) :=
  a.rawOffsets s ++ a.children.flatMap fun c => (c.walk s).offsets

def slotOK (s : Scheme) (b : Bytes) :=
  b.length = 80 ∧ match s with
    | .ml _ => b.drop 64 = List.replicate 16 0
    | _ => True

structure Coverage (a : Node) (s : Scheme) : Prop where
  distinct : (writes a s).Nodup
  total : (writes a s).length = (region a s).length
  bounds : ∀ j ∈ writes a s, j < (region a s).length
  slots : ∀ b ∈ region a s, slotOK s b
  raw : walkChecks (region a s) (a.rawOffsets s) (directClaims a s)
  inherited : ∀ c ∈ a.children, walkChecks (region a s) (c.walk s).offsets (c.lists s) ∧
    ((c.walk s).gap = true → (c.walk s).offsets.Pairwise (· < ·))

def lanePreimage (l : Lane) (slots : List Bytes) :=
  label (l.stem ++ "lane/v1") ++ List.replicate 3 0 ++ List.replicate 31 0 ++ [l.tag] ++
    wordBytes slots.length.toUInt64 ++ hash slots.flatten

def laneDigest (l : Lane) (cs : Claims) := hash (lanePreimage l (cs (.ml l)))

def preimage (iv : Digest256) (cs : Claims) (da : Digest256) (v : BytecodeClaim) :=
  digestBytes iv ++ hash (cs .xmss).flatten ++ hash (cs .sphincs).flatten ++
    laneDigest .ml44 cs ++ laneDigest (.wide .dsa65) cs ++ laneDigest (.wide .dsa87) cs ++
    digestBytes da ++ deferredBytes v.toWords

def publicDigest (iv : Digest256) (cs : Claims) (da : Digest256) (v : BytecodeClaim) :=
  keccak256 (preimage iv cs da v)

def childInput (iv : Digest256) (c : Child) :=
  publicDigest iv c.lists c.da c.summary.carriedClaim

/-- Image equality is an external typed-edge check. The guest reconstructs
the public input and obtains the fresh claim from the proof under the parent IV. -/
structure Edge (im : Image) (iv : Digest256) (c : Child) : Prop where
  same : c.image = im
  shape : announcedLayoutAndRate im.bytecode c.proof = some (c.layout, c.rate)
  stack : 16 ≤ c.layout.stackLog ∧ c.layout.stackLog ≤ 30
  rate : 1 ≤ c.rate ∧ c.rate ≤ 4
  code : c.layout.logBytecode = 21
  statementEq : c.summary.publicInput = childInput iv c
  fresh : c.summary.freshClaim.bytecodePoint.length = 25
  carried : c.summary.carriedClaim.bytecodePoint.length = 25
  sub : verifyDeferred im.bytecode iv c.summary.publicInput c.summary.freshClaim c.proof = true

def totalSlots (a : Node) := (schemes.map fun s => (region a s).length).sum

structure NodeChecks (g : Program) (a : Node) : Prop where
  iv : a.iv = fiatShamirIv g.image.bytecode
  cover : ∀ s, Coverage a s
  count : a.children.length ≤ 16
  addresses : totalSlots a < 2^30 ∧ 5 * totalSlots a < 2^30
  stock : g.stock a.stockX a.stockS a.stockProofs
  data : g.checkDA a
  pick : match a.ownDA with
    | some own => a.da = own
    | none => a.da = Vector.replicate 4 0 ∨ a.da ∈ a.children.map Child.da
  children : ∀ c ∈ a.children, Edge g.image a.iv c
  point : a.deferred.bytecodePoint.length = 25
  reduce : if a.children.isEmpty then a.deferred.bytecodePoint = List.replicate 25 0
           else LeanVM.Guest.Batch.batch 25 (a.children.map Child.summary) a.batchHints = some a.deferred
  statementEq : a.publicInput = publicDigest a.iv a.declared a.da a.deferred

def innerBranch (g : Program) (r : Lane → Route E) (a : Node) : Prop :=
  match a.direct with
  | none => a.tag = 0 ∧ ∀ l, a.rawML l = 0
  | some (t,d) => a.tag = t.tag ∧
    (∀ l, a.rawML l = if l.tag = t.tag then d.records.length else 0) ∧
    verifyDirect g.inner r t d

def verifyNode (g : Program) (r : Lane → Route E) (a : Node) :=
  innerBranch g r a ∧ NodeChecks g a

def finalCheck (g : Program) (a : Node) :=
  g.canonicalStock a.declared ∧ (∀ l, (a.declared (.ml l)).Pairwise (· < ·)) ∧
    a.deferred.Holds g.image.bytecode

theorem node_iff (g : Program) (a : Node) :
    verifyNode g compiledForms a ↔ verifyNode g original a := by rw [route_eq]

end MldsaGkr.Contraction.Sets
