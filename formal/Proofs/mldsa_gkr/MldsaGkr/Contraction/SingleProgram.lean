import MldsaGkr.Contraction.Evaluation

/-! The unchanged primitives are parameters shared by both evaluators. A node can have no
direct input, repeated records, duplicates outside the prefixes, and heterogeneous children. -/
namespace MldsaGkr.Contraction

abbrev Bytes := List UInt8
abbrev Hash := Bytes → Bytes

def label (s : String) := s.toUTF8.data.toList
def le32 (n : Nat) : Bytes := (List.range 4).map fun i => (n >>> (8*i)).toUInt8

def subtree (hash : Hash) (rows : List Bytes) : Nat → Nat → Bytes
  | 0, i =>
    let (tag,r) := match rows[i]? with
      | some row => ("mldsa/leaf/r",row)
      | none => ("mldsa/leaf/p",Verifier.Data.paddingRecord)
    hash (label tag ++ le32 i ++ r)
  | h+1, i => hash (label "mldsa/node/v1" ++ [0,0,0] ++
      subtree hash rows h (2*i) ++ subtree hash rows h (2*i+1))

def statement (hash : Hash) (rows : List Bytes) :=
  let n := rows.length
  hash (label "mldsa/stmt/v1" ++ [0,0,0] ++ le32 n ++ le32 (depth n) ++
    le32 1 ++ le32 0 ++ subtree hash rows (depth n) 0)

def publish (hash : Hash) (row : Bytes) :=
  hash (row.take 1312) ++ (row.drop 1312).take 32 ++ List.replicate 16 0

structure Direct (E : Type) where
  records : List Bytes
  digest : Bytes
  scalars : List E
  draws : List E
  openings : List Bytes
  proof : Bytes

inductive Scheme | xmss | sphincs | ml deriving DecidableEq
abbrev Claims := Scheme → List Bytes

structure Deferred (E : Type) where
  point : List E
  value : E

structure Walk where
  offsets : List Nat
  gap : Bool

structure Child (E : Type) where
  lists : Claims
  walk : Scheme → Walk
  da : Bytes
  proof : Bytes
  openings : List Bytes
  carried : Deferred E
  fresh : Deferred E

structure Node (E : Type) where
  rawML : Nat
  direct : Option (Direct E)
  stockX : List Bytes
  stockS : List Bytes
  stockProofs : Bytes
  declared : Claims
  duplicates : Claims
  rawOffsets : Scheme → List Nat
  children : List (Child E)
  ownDA : Option Bytes
  da : Bytes
  batchHints : Bytes
  star : E
  deferred : Deferred E
  publicInput : Bytes

variable {E : Type}

/-- One interpretation for a fixed image. The continuation checks include all unchanged
native operations on the actual operands, including full wiring, openings and cursor ends. -/
structure Program (E : Type) where
  image : Bytes
  vars : Nat
  hash : Hash
  encode : E → Bytes
  packed : Nat → E
  keccakWords : Nat → Nat
  arithmetic : Arithmetic E
  replayKeccak : Direct E → Replay × Replay → Prop
  authenticate : Direct E → Prop
  rowAndKeccak : Direct E → Observation E → Prop
  linearItems : Direct E → Observation E → Fin 685 → E
  wiringRingWhir : Direct E → Observation E → List E → Prop
  canonicalLists : Claims → Prop
  stock : List Bytes → List Bytes → Bytes → Prop
  checkDA : Node E → Prop
  verifySub : Bytes → Bytes → Bytes → List Bytes → Deferred E → Prop
  batchChallenge : List (Bytes × Deferred E × Deferred E) → Bytes → E
  batchSumcheck : List (Bytes × Deferred E × Deferred E) → Bytes → E → E → List E → E → Prop

def passed (c : Checks E) := ∀ t ∈ c.tests, t.1 = t.2

variable [Field E]

/-- Full inner check on the canonical decoded operands. Openings are back-reader tokens
in consumption order. Reversal does not reverse bytes within a token. -/
def verifyDirect (g : Program E) (r : Route E) (a : Direct E) : Prop :=
  let n := a.records.length
  let p := depth n
  let obs := observe g.arithmetic r p (g.keccakWords p) (a.scalars.getD · 0) (a.draws.getD · 0)
  1 ≤ n ∧ n ≤ 2^24 ∧ profile p ∧ (∀ row ∈ a.records, row.length = 1376) ∧
  a.digest = statement g.hash a.records ∧
  a.scalars.take 4 = [g.packed n,g.packed p,1,1] ∧
  a.proof = (a.scalars.map g.encode).flatten ++ a.openings.reverse.flatten ∧
  a.draws.length = obs.replayed.2.1.d ∧ obs.replayed.2.1.s ≤ a.scalars.length ∧
  g.replayKeccak a obs.replayed ∧ g.authenticate a ∧
  obs.roots.1 = obs.roots.2 ∧ (∀ t ∈ obs.products, passed t.2.2) ∧
  g.rowAndKeccak a obs ∧ (∀ b ∈ obs.bundles, passed b.last.checks) ∧
  g.wiringRingWhir a obs (List.ofFn (g.linearItems a obs))

theorem direct_iff (g : Program E) (a : Direct E) :
    verifyDirect g compiledForms a ↔ verifyDirect g original a := by rw [route_eq]

def directClaims (g : Program E) (a : Node E) : Claims
  | .xmss => a.stockX
  | .sphincs => a.stockS
  | .ml => (a.direct.toList.flatMap Direct.records).map (publish g.hash)

def region (a : Node E) (s : Scheme) := a.declared s ++ a.duplicates s

def walkChecks (table : List Bytes) (offsets : List Nat) (items : List Bytes) :=
  offsets.map (fun i => table[i]?) = items.map some

def writes (a : Node E) (s : Scheme) :=
  a.rawOffsets s ++ a.children.flatMap fun c => (c.walk s).offsets

/-- Distinct marks and strictly progressing same-mark walks give non-repetition.
The terminal count includes the duplicate suffix. -/
def coverage (g : Program E) (a : Node E) (s : Scheme) : Prop :=
  let table := region a s
  (writes a s).Nodup ∧ (writes a s).length = table.length ∧
  (∀ j ∈ writes a s, j < table.length) ∧
  walkChecks table (a.rawOffsets s) (directClaims g a s) ∧
  ∀ c ∈ a.children, walkChecks table (c.walk s).offsets (c.lists s) ∧
    ((c.walk s).gap = true → (c.walk s).offsets.Pairwise (· < ·))

def iv (g : Program E) := g.hash (label "leanvm-v1" ++ g.image)

def publicDigest (g : Program E) (claims : Claims) (da : Bytes) (v : Deferred E) :=
  let listHash := fun scheme => g.hash (claims scheme).flatten
  g.hash (iv g ++ listHash .xmss ++ listHash .sphincs ++ listHash .ml ++ da ++
    ((v.point ++ [v.value]).map g.encode).flatten)

def childInput (g : Program E) (c : Child E) := publicDigest g c.lists c.da c.carried

def batchTotal (a : Node E) (lam : E) (f : Deferred E → E) :=
  (a.children.zipIdx.map fun (c,i) => lam^(2*i) * (f c.fresh + lam * f c.carried)).sum

def batchChecks (g : Program E) (a : Node E) : Prop :=
  let ps := a.children.map fun c => (childInput g c,c.fresh,c.carried)
  let lam := g.batchChallenge ps a.batchHints
  let pt := a.deferred.point
  let weight := fun v : Deferred E => ((pt.zip v.point).map fun (x,y) => 1+x+y).prod
  a.deferred.value = a.star ∧
    g.batchSumcheck ps a.batchHints lam (batchTotal a lam Deferred.value) pt
      (a.star * batchTotal a lam weight)

def nodeChecks (g : Program E) (a : Node E) : Prop :=
  (∀ s, coverage g a s) ∧ a.children.length ≤ 16 ∧
  (region a .xmss).length + (region a .sphincs).length + (region a .ml).length < 2^30 ∧
  g.image.length = 8 * 2^g.vars ∧ a.deferred.point.length = g.vars ∧
  (∀ b ∈ region a .ml, b.length = 80 ∧ b.drop 64 = List.replicate 16 0) ∧
  g.stock a.stockX a.stockS a.stockProofs ∧
  g.checkDA a ∧
  (match a.ownDA with
   | some own => a.da = own
   | none => a.da = List.replicate 32 0 ∨ a.da ∈ a.children.map Child.da) ∧
  (∀ c ∈ a.children, c.fresh.point.length = g.vars ∧ c.carried.point.length = g.vars ∧
    g.verifySub (iv g) (childInput g c) c.proof c.openings c.fresh) ∧
  (if a.children.isEmpty then a.deferred.point = List.replicate g.vars 0 else batchChecks g a) ∧
  a.publicInput = publicDigest g a.declared a.da a.deferred

def innerBranch (g : Program E) (r : Route E) (a : Node E) : Prop :=
  match a.direct with
  | none => a.rawML = 0
  | some d => a.rawML = d.records.length ∧ verifyDirect g r d

def verifyNode (g : Program E) (r : Route E) (a : Node E) :=
  innerBranch g r a ∧ nodeChecks g a

/-- The final deferred comparison belongs to the root verifier, not a child execution. -/
def finalCheck (g : Program E) (a : Node E) :=
  let word := fun i => ((g.image.drop (8*i)).take 8).foldr (fun b x => b.toNat + 256*x) 0
  g.canonicalLists a.declared ∧ a.deferred.value =
    dot (2^g.vars) (fun i => g.packed (word i)) (chi a.deferred.point)

theorem node_iff (g : Program E) (a : Node E) :
    verifyNode g compiledForms a ↔ verifyNode g original a := by rw [route_eq]

end MldsaGkr.Contraction
