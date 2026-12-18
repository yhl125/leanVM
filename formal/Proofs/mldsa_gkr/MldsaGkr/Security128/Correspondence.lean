import MldsaGkr.Security128.Contraction

/-! Conditional LC and NC implications for the updated contraction observation.
    As in MldsaGkr.Contraction, the proof is an internal expanded string. Conversion
    at digest slots and equivalence to the checked native tape remain external. -/
namespace MldsaGkr.Security128.Contract

open LeanVM.Parameters MldsaGkr.Contraction
set_option maxHeartbeats 1000000

def verifyDirect (g : Program E) (r : Route E) (a : Direct E) : Prop :=
  let n := a.records.length
  let p := depth n
  let obs := observe g.arithmetic r p (g.keccakWords p) (a.scalars.getD · 0) (a.draws.getD · 0)
  1 ≤ n ∧ n ≤ 2^24 ∧ Contraction.profile p ∧ (∀ row ∈ a.records, row.length = 1376) ∧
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

def innerBranch (g : Program E) (r : Route E) (a : Node E) : Prop :=
  match a.direct with
  | none => a.rawML = 0
  | some d => a.rawML = d.records.length ∧ verifyDirect g r d

def verifyNode (g : Program E) (r : Route E) (a : Node E) :=
  innerBranch g r a ∧ nodeChecks g a

theorem node_iff (g : Program E) (a : Node E) :
    verifyNode g compiledForms a ↔ verifyNode g original a := by rw [route_eq]

variable {X : Type}

/-- Source-to-image correspondence. Sound decoding is universal, with no resource or
honesty premise. The converse constructs a trace when the canonical execution fits. -/
structure Implements (g : Program E) (vm : Machine E X) : Prop where
  decode : ∀ x, vm.valid g.image x →
    match vm.decode x with
    | .inl c => collision g.hash c
    | .inr a => vm.operands x a ∧ verifyNode g compiledForms a
  realize : ∀ a, vm.enough g.image a → verifyNode g compiledForms a → executes g vm a
  root : ∀ a, vm.checkRoot g.image a ↔ finalCheck g a

def LC (g : Program E) (vm : Machine E X) (n : Nat) : Prop :=
  ∀ x, vm.valid g.image x →
    match vm.decode x with
    | .inl c => collision g.hash c
    | .inr a =>
      vm.operands x a ∧
      (a.rawML = 0 → a.direct = none ∧ a.rawOffsets .ml = []) ∧
      (a.rawML ≠ n → decodeTag n a = none) ∧
      (a.rawML = n → ∃ d, decodeTag n a = some d ∧ d.records.length = n ∧
        verifyDirect g original d ∧ backed g a d)

def NC (g : Program E) (vm : Machine E X) : Prop :=
  ∀ x, vm.valid g.image x →
    match vm.decode x with
    | .inl c => collision g.hash c
    | .inr a =>
      vm.operands x a ∧ verifyNode g original a ∧
      (∀ s j, j < (region a s).length → (writes a s).count j = 1) ∧
      (vm.checkRoot g.image a ↔ finalCheck g a)

theorem single_NC (g : Program E) (vm : Machine E X) (h : Implements g vm) : NC g vm := by
  intro x hx
  have dec := h.decode x hx
  cases hd : vm.decode x with
  | inl c => rw [hd] at dec; exact dec
  | inr a =>
    rw [hd] at dec
    have ok := (node_iff g a).mp dec.2
    exact ⟨dec.1,ok,fun s => unique_writer g a s (ok.2.1 s),h.root a⟩

theorem single_LC (g : Program E) (vm : Machine E X) (h : Implements g vm)
    (n : Nat) (hn : 1 ≤ n) (_hi : n ≤ 2^24) : LC g vm n := by
  intro x hx
  have dec := single_NC g vm h x hx
  cases hd : vm.decode x with
  | inl c => rw [hd] at dec; exact dec
  | inr a =>
    rw [hd] at dec
    obtain ⟨ops,⟨branch,checks⟩,_⟩ := dec
    have hc := checks.1 .ml
    refine ⟨ops,?_,fun ne => by simp [decodeTag,ne],?_⟩
    · intro hz
      cases ha : a.direct with
      | none =>
        have walk := hc.2.2.2.1
        exact ⟨rfl,by simpa [walkChecks,directClaims,ha] using walk⟩
      | some d =>
        simp only [innerBranch,ha] at branch
        have pos := branch.2.1
        omega
    · intro he
      cases ha : a.direct with
      | none => simp only [innerBranch,ha] at branch; omega
      | some d =>
        simp only [innerBranch,ha] at branch
        exact ⟨d,by simp [decodeTag,he,ha],branch.1.symm.trans he,branch.2,real_writer g a d ha hc⟩

theorem execution_iff (g : Program E) (vm : Machine E X) (h : Implements g vm)
    (a : Node E) (fits : vm.enough g.image a) :
    executes g vm a ↔ verifyNode g original a := by
  constructor
  · rintro ⟨x,hx,hd,_⟩
    have dec := single_NC g vm h x hx
    rw [hd] at dec
    exact dec.2.1
  · exact fun ok => h.realize a fits ((node_iff g a).mpr ok)

theorem root_iff (g : Program E) (vm : Machine E X) (h : Implements g vm)
    (a : Node E) (fits : vm.enough g.image a) :
    (executes g vm a ∧ vm.checkRoot g.image a) ↔ (verifyNode g original a ∧ finalCheck g a) :=
  and_congr (execution_iff g vm h a fits) (h.root a)

theorem conditional (g : Program E) (vm : Machine E X) (h : Implements g vm) :
    (∀ n, 1 ≤ n → n ≤ 2^24 → LC g vm n) ∧ NC g vm ∧
    (∀ a, vm.enough g.image a →
      ((executes g vm a ∧ vm.checkRoot g.image a) ↔
       (verifyNode g original a ∧ finalCheck g a))) :=
  ⟨single_LC g vm h,single_NC g vm h,root_iff g vm h⟩

end MldsaGkr.Security128.Contract
