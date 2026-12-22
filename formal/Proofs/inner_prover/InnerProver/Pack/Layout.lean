import InnerProver.Pack.Sparse

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open Records
open MatrixRows (plane)

structure Layout {P : Nat} (g : Stack P) (i : Fin P) (x : Signed) (p : Position) (d : Decoded) : Prop where
  values : ∃ w, RecordValues x w p d
  read : ∀ (z : Zone) c, c < z.cols → ∀ j, j < z.rows →
    plane g i (z.base+z.rows*c+j) = z.data x p d c j
  matrix : ∀ u : Fin 16, ∀ b < 6, ∀ j < 168, ∀ l < 8,
    plane g i (sampleBit u b j l) = (bytes (stream d.rho u) (3*336))[b*168+j]!.toNat.testBit l
  ball : ∀ b < 2, ∀ j < 136, ∀ l < 8,
    plane g i (sampleBit 19 b j l) = p.ball[b*136+j]!.toNat.testBit l

variable {P : Nat} {g : Stack P} {i : Fin P} {x : Signed} {p : Position} {d : Decoded}

theorem layout_of {w a : Words} (rv : RecordValues x w p d) (h : Stored x p d a)
    (bits : ∀ k < 64*43026, plane g i k = atBit a k) : Layout g i x p d := by
  have tap {u b j l : Nat} (hu : Sampler u) (hb : b < span u) (hj : j < rate u) (hl : l < 8) :
      plane g i (sampleBit u b j l) = atBit a (sampleBit u b j l) := by
    have := sampleBound hu hb hj
    exact bits _ (by unfold sampleBit; omega)
  refine ⟨⟨_,rv⟩,?_,?_,?_⟩
  · intro z c hc j hj
    exact (bits _ (lt_of_lt_of_le (in_stripe hc hj) z.bounds.2)).trans (h.read z c hc j hj)
  · intro u b hb j hj l hl
    have m := h.samples.2 u
    unfold Reads at m
    have e := tap (b:=b) (j:=j) (l:=l) (.inl u.isLt)
    simp only [rate,span,ite_eq_left u.isLt] at m e
    exact (e hb hj hl).trans (m b hb j hj l hl)
  · intro b hb j hj l hl
    exact (tap (.inr rfl) hb hj hl).trans (h.samples.1 b hb j hj l hl)

namespace Layout

theorem area (h : Layout g i x p d) (z : Zone) {j : Nat} (hj : j < z.rows)
    (hc : 0 < z.cols) : plane g i (z.base+j) = z.data x p d 0 j := by
  simpa only [Nat.mul_zero,Nat.add_zero] using h.read z 0 hc j hj

theorem own (h : Layout g i x p d) (t : Table) (r c : Nat)
    (hr : r < t.height) (lo : views t ≤ c) (hi : c < t.primary+t.gates) :
    column g i t r c = entry x p d t r c := by
  have e := h.read (.table t) (c-views t) (by change _ < count t; unfold count; omega) r hr
  change plane g i (t.base+t.height*(c-views t)+r) = entry x p d t r (views t+(c-views t)) at e
  rw [← col_addr,Nat.add_sub_of_le lo] at e
  exact e

theorem column_eq (h : Layout g i x p d) (t : Table) (r c : Nat) (hr : r < t.height)
    (hc : c < t.primary+t.gates) : column g i t r c = entry x p d t r c := by
  by_cases lo : views t ≤ c
  · exact h.own t r c hr lo hc
  obtain ⟨w,v⟩ := h.values
  cases t <;> simp only [views,Table.height,not_le] at lo hr <;> try omega
  · have a : column g i .sb r c = column g i .sj (r/256) c := by
      simp [column,columnOffset,lo,Table.height]
    rw [a,h.own _ _ _ (by change _ < 64; omega) (Nat.zero_le _) (by exact lo),
      entry,entry,ite_eq_left (show c < Table.sj.primary from lo),
      ite_eq_left (show c < Table.sb.primary by change c < 13; omega),sb_bit v,ite_eq_left lo]
    rfl
  · have a : column g i .hd r c = column g i .he 0 c := by
      simp [column,columnOffset,lo,Table.height]
    rw [a,h.own _ _ _ (by decide) (Nat.zero_le _) (by change c < 63; omega),
      entry,entry,ite_eq_left (show c < Table.he.primary from lo),
      ite_eq_left (show c < Table.hd.primary by change c < 48; omega),hd_fields,ite_eq_left lo]
    rfl

theorem primary (h : Layout g i x p d) (t : Table) (r c : Nat)
    (hr : r < t.height) (hc : c < t.primary) :
    plane g i (columnOffset t r c) = (valueAt x p d t r).testBit c :=
  (h.column_eq t r c hr (by omega)).trans (ite_eq_left hc)

theorem actual (h : Layout g i x p d) (t : Table) (r : Nat) (hr : r < t.height) :
    let c := rowCol g i t r
    template t c (publicBit t r) = circuit x p d t r ∧
    wires c t.primary t.gates = aux (circuit x p d t r) := by
  intro c
  have e (j : Nat) (hj : j < t.primary+t.gates) : c j = entry x p d t r j :=
    (rowCol_eq g i t r j hj).trans (h.column_eq t r j hr hj)
  refine ⟨same_program t _ (fun j hj => (e j (by omega)).trans (ite_eq_left hj)),?_⟩
  have len := aux_length x p d t r
  unfold wires
  apply List.ext_getElem (by simp [len])
  intro j hj ha
  rw [List.getElem_map,List.getElem_range,e _ (by omega),entry,
    ite_eq_right (by omega),Nat.add_sub_cancel_left,getElem!_pos (aux (circuit x p d t r)) j ha]

theorem row (h : Layout g i x p d) (t : Table) (r : Nat) (hr : r < t.height) : RowAt g i t r := by
  obtain ⟨_,v⟩ := h.values
  obtain ⟨a,b⟩ := h.actual t r hr
  dsimp only [RowAt]
  rw [a,b]
  exact point_of_aux (rows v t r hr)

theorem cube (h : Layout g i x p d) (t : Table) : CubeRows g i t :=
  fun _ _ _ => h.row t _ (Nat.mod_lt _ (by cases t <;> decide))

theorem output (h : Layout g i x p d) (t : Table) (r : Nat) (hr : r < t.height) :
    let c := rowCol g i t r
    (template t c (publicBit t r)).read c t.primary = (circuit x p d t r).eval := by
  obtain ⟨a,b⟩ := h.actual t r hr
  dsimp only
  rw [a]
  exact read_of_aux _ _ _ _ b

end Layout

end MldsaGkr.Prover.Pack
