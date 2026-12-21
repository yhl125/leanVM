import MldsaGkr.Contraction.Sets.Edges

namespace MldsaGkr.Contraction.Sets
open LeanVM.Parameters

theorem unique_writer (a : Node) (s : Scheme) (h : Coverage a s)
    (j : Nat) (hj : j < (region a s).length) : (writes a s).count j = 1 := by
  have sub : writes a s ⊆ List.range (region a s).length :=
    fun _ h' => List.mem_range.mpr (h.bounds _ h')
  have perm := (h.distinct.subperm sub).perm_of_length_le
    (by simp only [List.length_range,h.total,le_refl])
  rw [perm.count_eq]
  exact List.nodup_range.count_of_mem (List.mem_range.mpr hj)

def backed (a : Node) (l : Lane) (d : Direct E) : Prop :=
  ∀ j ∈ a.rawOffsets (.ml l), j < (a.declared (.ml l)).length →
    ∃ (i : Nat) (row : Bytes), (a.rawOffsets (.ml l))[i]? = some j ∧
      d.records[i]? = some row ∧ (a.declared (.ml l))[j]? = some (publish l row)

theorem real_writer (a : Node) (l : Lane) (d : Direct E)
    (hd : selected a l = some d) (hc : Coverage a (.ml l)) : backed a l d := by
  intro j hj hpub
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
  have walk := hc.raw
  revert walk
  delta walkChecks
  intro walk
  simp only [directClaims, hd, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at walk
  have atI := congrArg (fun xs : List (Option Bytes) => xs[i]?) walk
  simp only [List.getElem?_map, hi, Option.map_some, region,
    List.getElem?_append_left hpub] at atI
  cases h : d.records[i]? with
  | none => simp [h] at atI
  | some row => exact ⟨i,row,hi,h,by simpa [h] using atI⟩

def decodeTag (l : Lane) (n : Nat) (a : Node) :=
  if a.rawML l = n then selected a l else none

def noDirect (a : Node) :=
  a.tag = 0 ∧ a.direct = none ∧ ∀ l, a.rawML l = 0 ∧ a.rawOffsets (.ml l) = []

variable {g : Program} {a : Node}

theorem inactive (ok : verifyNode g original a) (l : Lane) (z : a.rawML l = 0) :
    selected a l = none ∧ a.rawOffsets (.ml l) = [] := by
  have off : selected a l = none := by
    have branch := ok.1
    cases h : a.direct with
    | none => simp [selected,h]
    | some pair =>
      obtain ⟨t,d⟩ := pair
      simp only [innerBranch,h] at branch
      have ne : l.tag ≠ t.tag := by
        intro eq
        have len := branch.2.1 l
        rw [ite_eq_left eq] at len
        have pos := branch.2.2.1.1
        omega
      simp [selected,h,ne]
  have walk := (ok.2.cover (.ml l)).raw
  revert walk
  delta walkChecks
  intro walk
  exact ⟨off,by simpa [directClaims,off] using walk⟩

theorem no_direct (ok : verifyNode g original a) (zero : ∀ l, a.rawML l = 0) : noDirect a := by
  have branch := ok.1
  cases h : a.direct with
  | none =>
    simp only [innerBranch,h] at branch
    exact ⟨branch.1,h,fun l => ⟨zero l,(inactive ok l (zero l)).2⟩⟩
  | some pair =>
    obtain ⟨t,d⟩ := pair
    simp only [innerBranch,h] at branch
    have len := branch.2.1 t
    rw [ite_eq_left rfl,zero t] at len
    have pos := branch.2.2.1.1
    omega

theorem active (ok : verifyNode g original a) (l : Lane) (n : Nat)
    (hn : 1 ≤ n) (he : a.rawML l = n) :
    ∃ d, a.tag = l.tag ∧ a.direct = some (l,d) ∧ decodeTag l n a = some d ∧
      d.records.length = n ∧ verifyDirect g.inner original l d ∧ backed a l d ∧
      ∀ k, k ≠ l → a.rawML k = 0 := by
  have branch := ok.1
  cases hd : a.direct with
  | none =>
    simp only [innerBranch,hd] at branch
    have := branch.2 l
    omega
  | some pair =>
    obtain ⟨t,d⟩ := pair
    simp only [innerBranch,hd] at branch
    have len := branch.2.1 l
    split at len
    · rename_i same
      have eq : l = t := Lane.tag_injective same
      subst t
      have sel : selected a l = some d := by simp [selected,hd]
      refine ⟨d,branch.1,rfl,by rw [decodeTag,ite_eq_left he,sel],len.symm.trans he,
        branch.2.2,real_writer a l d sel (ok.2.cover _),?_⟩
      intro k ne
      exact (branch.2.1 k).trans (ite_eq_right (fun eq => ne (Lane.tag_injective eq)))
    · omega

set_option genSizeOf false
set_option genInjectivity false

/-- One decoder on actual operands, including arbitrary advice and aliasing. -/
structure Machine (X : Type) where
  valid : Image → X → Prop
  decode : X → Collision ⊕ Node
  operands : X → Node → Prop
  enough : Image → Node → Prop
  checkRoot : Image → Node → Prop

variable {X : Type}

def executes (g : Program) (vm : Machine X) (a : Node) :=
  ∃ x, vm.valid g.image x ∧ vm.decode x = .inr a ∧ vm.operands x a

/-- External source-to-image contract. The capacity premise applies only to realization. -/
structure Implements (g : Program) (vm : Machine X) : Prop where
  bound : CommonImage g.image
  decode : ∀ x, vm.valid g.image x →
    match vm.decode x with
    | .inl c => collision hash c
    | .inr a => vm.operands x a ∧ verifyNode g compiledForms a
  realize : ∀ a, vm.enough g.image a → verifyNode g compiledForms a → executes g vm a
  root : ∀ a, vm.checkRoot g.image a ↔ finalCheck g a

def NC (g : Program) (vm : Machine X) : Prop :=
  ∀ x, vm.valid g.image x →
    match vm.decode x with
    | .inl c => collision hash c
    | .inr a =>
      vm.operands x a ∧ verifyNode g original a ∧
      (∀ s j, j < (region a s).length → (writes a s).count j = 1) ∧
      (∀ c ∈ a.children, CheckedEdge g a c) ∧
      ((∀ l, a.rawML l = 0) → noDirect a) ∧
      (vm.checkRoot g.image a ↔ finalCheck g a)

def LC (g : Program) (vm : Machine X) (l : Lane) (n : Nat) : Prop :=
  ∀ x, vm.valid g.image x →
    match vm.decode x with
    | .inl c => collision hash c
    | .inr a =>
      vm.operands x a ∧
      (a.rawML l = 0 → selected a l = none ∧ a.rawOffsets (.ml l) = []) ∧
      (a.rawML l ≠ n → decodeTag l n a = none) ∧
      (a.rawML l = n → ∃ d, a.tag = l.tag ∧ a.direct = some (l,d) ∧
        decodeTag l n a = some d ∧ d.records.length = n ∧
        verifyDirect g.inner original l d ∧ backed a l d ∧ ∀ k, k ≠ l → a.rawML k = 0)

theorem single_NC (g : Program) (vm : Machine X) (h : Implements g vm) : NC g vm := by
  intro x hx
  have dec := h.decode x hx
  cases hd : vm.decode x with
  | inl c => rw [hd] at dec; exact dec
  | inr a =>
    rw [hd] at dec
    have ok := (node_iff g a).mp dec.2
    exact ⟨dec.1,ok,fun s => unique_writer a s (ok.2.cover s),
      fun _ mem => edge_checks h.bound ok.2 mem,no_direct ok,h.root a⟩

theorem single_LC (g : Program) (vm : Machine X) (h : Implements g vm)
    (l : Lane) (n : Nat) (hn : admitted l n) : LC g vm l n := by
  intro x hx
  have dec := single_NC g vm h x hx
  cases hd : vm.decode x with
  | inl c => rw [hd] at dec; exact dec
  | inr a =>
    rw [hd] at dec
    exact ⟨dec.1,inactive dec.2.1 l,fun ne => ite_eq_right ne,active dec.2.1 l n hn.1⟩

theorem execution_iff (g : Program) (vm : Machine X) (h : Implements g vm)
    (a : Node) (fits : vm.enough g.image a) :
    executes g vm a ↔ verifyNode g original a := by
  constructor
  · rintro ⟨x,hx,hd,_⟩
    have dec := single_NC g vm h x hx
    rw [hd] at dec
    exact dec.2.1
  · exact fun ok => h.realize a fits ((node_iff g a).mpr ok)

theorem root_iff (g : Program) (vm : Machine X) (h : Implements g vm)
    (a : Node) (fits : vm.enough g.image a) :
    (executes g vm a ∧ vm.checkRoot g.image a) ↔ (verifyNode g original a ∧ finalCheck g a) :=
  and_congr (execution_iff g vm h a fits) (h.root a)

end MldsaGkr.Contraction.Sets
