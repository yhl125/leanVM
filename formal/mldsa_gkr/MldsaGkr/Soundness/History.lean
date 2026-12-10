import MldsaGkr.Soundness.Whir

namespace MldsaGkr
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Whir.Sound VerifierProgram

variable {p : Nat}

def stackWords (q : Column (16+p)) : MldsaGkr.Bridge.Records.Stack (2^p) :=
  fun i => (q.values.get ⟨i, by
    have h : 2^(16+p) = 2^p * 65536 := by rw [pow_add,Nat.mul_comm]; rfl
    exact i.isLt.trans_eq h.symm⟩).toBitVec

def beforeRoot : Ev → Bool | .commit .. => false | _ => true

/-- Match the work, coordinates and response immediately after the first commitment. -/
def rootAnswer (mu : Nat) (h : List Ev) : Option (List E × E) := do
  let .commit _ _ _ :: .grind 15 :: rest := h.dropWhile beforeRoot | none
  let xs ← (rest.take mu).mapM fun e => match e with | .sample x => some x | _ => none
  let .read y ← rest[mu]? | none
  return (xs,y)

noncomputable def rootList (s : Schedule p) (h : List Ev) :=
  Candidates (16+p) 1 ((codes s 0).thr 0) (wordOf (commits h) 0)

noncomputable def selected (s : Schedule p) (h : List Ev) (q : Column (16+p)) : Prop :=
  ∃ z y, rootAnswer (16+p) h = some (z,y) ∧ q ∈ oodCands (rootList s h) z y

noncomputable def GoodCand (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) (h : List Ev) :=
  ∃ q, selected s h q ∧ Good n (innerBytes d) (stackWords q)

def badCandidate (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) (h : List Ev)
    (q : Column (16+depth n)) := ¬ (selected s h q ∧ Good n (innerBytes d) (stackWords q))

def TraceGood (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) (h : List Ev) :=
  ∀ tr, (programG n s d).after h = some (.ret (true,tr)) →
    traceGood (codes s) 0 (lvl0Pred (16+depth n) (badCandidate n s d h)) tr (commits h)

theorem goodCand_of_trace {n} {s : Schedule (depth n)} (hs : Checked (depth n) s) {d h}
    (ha : (program n s d).after h = some (.ret true)) (hg : TraceGood n s d h) : GoodCand n s d h := by
  classical
  rw [program] at ha
  obtain ⟨⟨_,tr⟩,l,l',rfl,ht,he⟩ := after_bind_ret ha
  obtain ⟨rfl,rfl⟩ := after_ret_eq he
  simp only [List.append_nil] at hg ⊢
  have F := root_facts hs
  obtain ⟨q,_,hb⟩ := exists_good_candidate (codes s) (by change 6 ≤ 16+depth n; lia)
    F.columns F.rate F.fold F.start (roundBounds hs 0).hA _ tr _ (hg tr ht)
  exact ⟨q,Classical.not_not.mp hb⟩

end MldsaGkr
