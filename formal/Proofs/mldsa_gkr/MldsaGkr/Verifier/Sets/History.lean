import MldsaGkr.Verifier.Sets.Execution
import MldsaGkr.Soundness.History
import MldsaGkr.Verifier.Premises

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front

abbrev Candidate (n : Bridge.StatementTree.Shape) := Column (17+n.depth)

def stack (n : Bridge.StatementTree.Shape) (q : Candidate n) : Bridge.Sets.Stack (2^n.depth) := fun i =>
  (q.values.get ⟨i.val, by
    have hs : 2^(17+n.depth) = 2^n.depth * 131072 := by rw [pow_add,Nat.mul_comm]; rfl
    exact i.isLt.trans_eq hs.symm⟩).toBitVec

def stackOf (n : Bridge.StatementTree.Shape) (p : Nat) (q : Column (17+p)) : Option (Bridge.Sets.Stack (2^n.depth)) :=
  if h : p = n.depth then some (stack n (h ▸ q : Column (17+n.depth))) else none

theorem stackOf_eq (n : Bridge.StatementTree.Shape) (q : Candidate n) : stackOf n n.depth q = some (stack n q) := by
  rw [stackOf,dite_eq_left rfl]

def fixedCodes (v : Variant) (n i : Nat) :=
  match preflight v n with
  | some s => codes s i
  | none => Whir.Params.mkCode Whir.Params.junkCert 0

theorem fixedCodes_eq {v : Variant} {n : Nat} {s : Schedule (depth n)}
    (sel : preflight v n = some s) : fixedCodes v n = codes s := by
  funext i
  rw [fixedCodes,sel]

theorem fixedCodes_stock (v : Variant) {n p : Nat} (ok : validSize n p = true) (i : Nat) :
    (fixedCodes v n i).ℓ = Whir.Params.foldOf (17+p) 1 i := by
  obtain ⟨valid,rfl,lo,hi⟩ := fixed_domain v ok
  have cfg := (Profiles.stock v lo (by omega)).1
  rw [ite_eq_left (show depth n ≤ 13 by omega)] at cfg
  rw [fixedCodes_eq (preflight_eq v valid)]
  delta Whir.Params.foldOf codes Whir.Params.mkCode
  rw [cfg]
  split <;> rfl

noncomputable def L0 (v : Variant) (n : Nat) (h : List Ev) :=
  Candidates (17+depth n) 1 (fixedCodes v n 0).A (rootWord h)

def sep (v : Variant) (n : Nat) (h : List Ev) :=
  ∃ z, oodPoint (17+depth n) h = some z ∧ OodSep (L0 v n h) (List.ofFn z)

noncomputable def oodLeft (v : Variant) (n : Nat) (h : List Ev) : Set (Candidate (shape n)) :=
  match oodPoint (17+depth n) h, oodAnswer (17+depth n) h with
  | some z, some c => oodCands (L0 v n h) (List.ofFn z) c
  | _, _ => ∅

noncomputable def gStar (v : Variant) (n : Nat) (h : List Ev) : Option (Candidate (shape n)) :=
  open Classical in if e : (oodLeft v n h).Nonempty then some e.choose else none

theorem gStar_mem {v n h q} : gStar v n h = some q ↔ q ∈ oodLeft v n h := by
  have hs : (oodLeft v n h).Subsingleton := by
    unfold oodLeft
    split
    · intro a ha b hb
      exact hb.2.2 a ha.1 ha.2.1
    · exact Set.subsingleton_empty
  unfold gStar
  split
  next he =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ he.choose_spec, fun e => hs he.choose_spec e⟩
  next he =>
    simp only [reduceCtorEq, false_iff]
    exact fun e => he ⟨q,e⟩

def goodCand (v : Variant) (n : Nat) (d : Digest) (h : List Ev) := ∃ q g,
  gStar v n h = some q ∧ stackOf (shape n) (depth n) q = some g ∧ GoodSet (params v) n (innerBytes d) g

def badQ (v : Variant) (n : Nat) (d : Digest) (h : List Ev) (q : Candidate (shape n)) :=
  gStar v n h ≠ some q ∨ ∀ g, stackOf (shape n) (depth n) q = some g → ¬ GoodSet (params v) n (innerBytes d) g

def innerGoodRun (v : Variant) (n : Bridge.StatementTree.Count) (d : Digest) (h : List Ev) : Prop :=
  ∀ tr, (innerProgramG v n.val n.depth d).after h = some (.ret (true,tr)) →
    Whir.Sound.traceGood (fixedCodes v n.val) 0 (Whir.Sound.lvl0Pred (17+n.depth)
      (badQ v n.val d h)) tr (commits h)

def traceGood (v : Variant) (n : Nat) (d : Digest) (h : List Ev) :=
  ∀ tr, (programG v n d).after h = some (.ret (true,tr)) →
    Whir.Sound.traceGood (fixedCodes v n) 0 (Whir.Sound.lvl0Pred (17+depth n) (badQ v n d h)) tr (commits h)

theorem fixed_table_history (v : Variant) (n : Bridge.StatementTree.Count) (d : Digest) (h : List Ev) :
    traceGood v n.val d h ↔ innerGoodRun v n d h := by
  have ok : validSize n.val n.depth = true := (validSize_iff ..).mpr ⟨⟨n.positive,n.bounded⟩,rfl⟩
  rw [traceGood,innerGoodRun,fixed_table_trace v ok]

theorem startOnRun (v : Variant) {n : Nat} {h : List Ev} {s : Schedule (depth n)}
    (_ok : preflight v n = some s) (_hp : h.map EvOp <+: programOps v s) :
    pointStart (17+depth n) h = 5 := rfl

end MldsaGkr.Verifier.Sets
