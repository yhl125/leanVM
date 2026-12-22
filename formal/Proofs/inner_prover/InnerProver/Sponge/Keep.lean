import InnerProver.Sponge.Shape

namespace MldsaGkr.Prover.Sponge
open Inputs Values Bridge.ConstraintWiring Bridge.PhysicalGadgets

theorem optionLoop {α β : Type} {xs : List α} {u v : β} {f : α → β → Option (ForInStep β)}
    (P : β → Prop) (init : P u) (h : forIn xs u f = some v)
    (next : ∀ i ∈ xs, ∀ z, P z → ∀ y, f i z = some y → ∃ t, y = .yield t ∧ P t) :
    P v := by
  induction xs generalizing u with
  | nil => exact Option.some.inj h ▸ init
  | cons a xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨y,hy,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,rfl,ht⟩ := next a (by simp) u init y hy
    exact ih ht hs (fun i hi => next i (by simp [hi]))

theorem rangeLoop {u v : Words} {xs : Std.Legacy.Range} {f : Nat → Words → Option (ForInStep Words)}
    (P : Words → Prop) (init : P u) (h : forIn xs u f = some v)
    (next : ∀ i, xs.start ≤ i → i < xs.stop → ∀ z, P z →
      ∀ y, f i z = some y → ∃ t, y = .yield t ∧ P t) : P v := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  apply optionLoop P init h
  intro i hi
  have h' := Std.Legacy.Range.mem_of_mem_range' hi
  exact next i h'.1 h'.2.1

def Keeps (u v : Words) := v.size = u.size ∧ ∀ j, Reserved j → rd v j = rd u j

theorem Keeps.refl (w : Words) : Keeps w w := ⟨rfl,fun _ _ => rfl⟩

theorem Keeps.write {u v : Words} (p : Keeps u v) (k : Nat) (x : UInt64)
    (free : ¬Reserved k) : Keeps u (v.set! k x) := by
  refine ⟨by rw [Array.size_set!,p.1],?_⟩
  intro j hj
  unfold rd
  rw [Array.getElem!_set!_ne _ _ _ _ (by rintro rfl; contradiction)]
  exact p.2 j hj

private theorem table_free (t : Table) (row col : Nat) (hr : row < t.height)
    (hc : col < t.primary+t.gates)
    (lo : (match t with | .sb => 11 | .hd => 32 | _ => 0) ≤ col) :
    ¬Reserved (columnOffset t row col / 64) := by
  cases t <;> simp only [Table.height,Table.primary,Table.gates,columnOffset,Table.base,Reserved]
    at hr hc lo ⊢ <;> (try split_ifs) <;> omega

private theorem table_keep {w u v : Words} (x : Signed) (p : Position) (t : Table)
    (pre : Keeps w u) (h : tableWords u x p t = some v) : Keeps w v := by
  unfold tableWords at h
  obtain ⟨a,hloop,hend⟩ := Option.bind_eq_some_iff.mp h
  have ret : a.1 = v := Option.some.inj hend
  rw [← ret]
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  apply optionLoop (fun a => Keeps w a.1) pre hloop
  intro i hi z prev y step
  have hr : i < t.height := (Std.Legacy.Range.mem_of_mem_range' hi).2.1
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨full,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,hg,step⟩ := Option.bind_eq_some_iff.mp step
  have size : full.size = t.primary+t.gates := eq_of_beq (guard_true hg)
  obtain ⟨o,hw,finish⟩ := Option.bind_eq_some_iff.mp step
  refine ⟨_,(Option.some.inj finish).symm,?_⟩
  apply rangeLoop (Keeps w) prev hw
  intro j hj bound a ph b hb
  refine ⟨_,(Option.some.inj hb).symm,?_⟩
  exact ph.write _ _ (table_free t i j hr (lt_of_lt_of_eq bound size) (by cases t <;> exact hj))

private theorem foldKeep {u w : Words} {xs : Std.Legacy.Range} {f : Words → Nat → Words}
    (pre : Keeps w u)
    (next : ∀ i, i < xs.stop → ∀ z, Keeps w z → Keeps w (f z i)) :
    Keeps w ((List.range' xs.start xs.size xs.step).foldl f u) := by
  suffices ∀ l : List Nat, (∀ i ∈ l, i < xs.stop) → ∀ v, Keeps w v → Keeps w (l.foldl f v) from
    this _ (fun _ h => (Std.Legacy.Range.mem_of_mem_range' h).2.1) u pre
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    intro h v p
    exact ih (fun i hi => h i (by simp [hi])) _ (next a (h a (by simp)) v p)

private theorem planes_keep {w u : Words} (a : Poly) (width : Nat) (base : Nat → Nat)
    (pre : Keeps w u) (free : ∀ b < width, ∀ j < a.size, ¬Reserved ((base b+j)/64)) :
    Keeps w (writePlanes u a width base) := by
  simp only [writePlanes,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  apply foldKeep (xs:=[:a.size:64]) pre
  intro i hi v h
  apply foldKeep (xs:=[:width]) h
  intro j hj z hz
  exact hz.write _ _ (free j hj i hi)

theorem pack_keep {x : Signed} {v : Words} (h : pack x = some v) :
    ∃ w p, position x = some (w,p) ∧ (Lengths 4 (p.transforms,p.quotients) →
      Keeps (fields w x p.digits) v) := by
  unfold pack at h
  obtain ⟨⟨w,p⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨w,p,hp,?_⟩
  intro lengths
  let z := fields w x p.digits
  obtain ⟨u,ht,h⟩ := Option.bind_eq_some_iff.mp h
  have kept : Keeps z u := by
    apply optionLoop (Keeps z) (Keeps.refl _) ht
    intro t _ v pre y hy
    obtain ⟨out,ho,he⟩ := Option.bind_eq_some_iff.mp hy
    exact ⟨out,(Option.some.inj he).symm,table_keep _ _ _ pre ho⟩
  obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp h
  have kept' : Keeps z a := by
    apply rangeLoop (Keeps z) kept ha
    intro m _ hm v pre y hy
    obtain ⟨out,ho,he⟩ := Option.bind_eq_some_iff.mp hy
    refine ⟨out,(Option.some.inj he).symm,?_⟩
    apply rangeLoop (Keeps z) pre ho
    intro k _ hk v pre y hy
    refine ⟨_,(Option.some.inj hy).symm,?_⟩
    change m < 13 at hm
    change k < 8 at hk
    apply planes_keep
    · apply planes_keep _ _ _ pre
      intro b hb j hj
      have len : (p.transforms[m]!.layers[k+1]!).size = 256 :=
        lengths.2.2 m hm (by omega) k hk
      unfold outputBase Reserved
      omega
    · intro b hb j hj
      unfold auxBase Reserved
      omega
  have ret : writePlanes a p.quotients 26 quotientBase = v := Option.some.inj he
  rw [← ret]
  apply planes_keep _ _ _ kept'
  intro b hb j hj
  have len : p.quotients.size = 4*256 := lengths.1
  unfold quotientBase Reserved
  omega

end MldsaGkr.Prover.Sponge
