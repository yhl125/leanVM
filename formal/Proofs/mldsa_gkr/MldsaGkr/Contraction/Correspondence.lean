import MldsaGkr.Contraction.SingleProgram

namespace MldsaGkr.Contraction

variable {E X : Type}

theorem unique_writer (g : Program E) (a : Node E) (s : Scheme) (hc : coverage g a s)
    (j : Nat) (hj : j < (region a s).length) : (writes a s).count j = 1 := by
  obtain ⟨nodup,len,bounds,_⟩ := hc
  have sub : writes a s ⊆ List.range (region a s).length :=
    fun _ h => List.mem_range.mpr (bounds _ h)
  have perm := (nodup.subperm sub).perm_of_length_le (by simp only [List.length_range,len,le_refl])
  rw [perm.count_eq]
  exact List.nodup_range.count_of_mem (List.mem_range.mpr hj)

def backed (g : Program E) (a : Node E) (d : Direct E) : Prop :=
  ∀ j ∈ a.rawOffsets .ml, j < (a.declared .ml).length →
    ∃ (i : Nat) (row : Bytes), (a.rawOffsets .ml)[i]? = some j ∧ d.records[i]? = some row ∧
      (a.declared .ml)[j]? = some (publish g.hash row)

theorem real_writer (g : Program E) (a : Node E) (d : Direct E)
    (hd : a.direct = some d) (hc : coverage g a .ml) : backed g a d := by
  intro j hj hpub
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
  have walk := hc.2.2.2.1
  simp only [walkChecks, directClaims, hd, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at walk
  have atI := congrArg (fun l : List (Option Bytes) => l[i]?) walk
  simp only [List.getElem?_map, hi, Option.map_some, region,
    List.getElem?_append_left hpub] at atI
  cases h : d.records[i]? with
  | none => simp [h] at atI
  | some row => exact ⟨i,row,hi,h,by simpa [h] using atI⟩

def decodeTag (n : Nat) (a : Node E) := if a.rawML = n then a.direct else none

abbrev Collision := Bytes × Bytes
def collision (hash : Hash) (c : Collision) := c.1 ≠ c.2 ∧ hash c.1 = hash c.2

/-- The decoder and the operand relation are fixed for the whole image, before preparation.
X ranges over executions, including arbitrary advice and overlapping addresses. -/
structure Machine (E X : Type) where
  valid : Bytes → X → Prop
  decode : X → Collision ⊕ Node E
  operands : X → Node E → Prop
  enough : Bytes → Node E → Prop
  checkRoot : Bytes → Node E → Prop

def executes (g : Program E) (vm : Machine E X) (a : Node E) :=
  ∃ x, vm.valid g.image x ∧ vm.decode x = .inr a ∧ vm.operands x a

variable [Field E]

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

end MldsaGkr.Contraction
