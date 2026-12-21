import MldsaGkr.Bridge.Sets.Products

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec Rows Rows.Parametric
open MLDSA.Lemmas.Parametric.Hints (endpoint)

variable {p : Params} {v : View} {P : Nat} {g : Stack P}

theorem tag_bounds (hp : Wide p) (h : HintPins p v) (s : Fin 128) (r y : Nat)
    (eq : tag p v s = some (r,y)) : r < p.k ∧ y < 256 ∧ s.val < p.ω := by
  with_reducible
    have b := (end_iff p hp (hints p v)).mp ⟨_,h.endRow⟩
    have tok := ((wired_slot p hp _ b s _).mp (slot_ok hp h s)).2.symm.trans eq
    obtain ⟨hr,interval,hy⟩ := (token_iff p hp _ b r y s.val _).mp tok
    unfold Interval at interval
    have last := (show Bounds p (hints p v) from b)
    unfold Bounds at last
    exact ⟨hr,hy ▸ (hints p v)[s.val]!.toNat_lt,
      interval.2.trans_le ((monotone b hr le_rfl).trans last.2)⟩

theorem hint_match (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (h : HintPins p (position g i)) (r : Fin p.k) (j : Fin 256) :
    rd p (position g i) (256*r.val+j.val) 23 = true ↔
      ∃ s, tag p (position g i) s = some (r.val,j.val) := by
  have eq := exact_keys hp cap prod.hint
  have k : p.k ≤ 8 := by rcases hp with rfl|rfl <;> decide
  constructor
  · intro flag
    have mem : pairToken p i 3 r j ∈ hintKeys p g := by
      rw [eq]
      exact mem_selected.mpr ⟨(i,r,j), ite_eq_left flag⟩
    obtain ⟨⟨i',s⟩,he⟩ := mem_selected.mp mem
    dsimp only at he
    split at he
    · obtain ⟨⟨r',y⟩,ht,hk⟩ := Option.map_eq_some_iff.mp he
      have ei : i' = i := congrArg Token.pos hk
      subst i'
      obtain ⟨hr,hy,_⟩ := tag_bounds hp h s r' y ht
      obtain ⟨_,er,ey⟩ := pair_eq (show r' < 512 by omega) (show r.val < 512 by omega)
        (show y < 2^23 by omega) (show j.val < 2^23 by omega) hk
      exact ⟨s,by rw [ht,er,ey]⟩
    · cases he
  · rintro ⟨s,ht⟩
    have live := (tag_bounds hp h s _ _ ht).2.2
    have mem : pairToken p i 3 r j ∈ flagKeys p g := by
      rw [← eq]
      apply mem_selected.mpr
      exact ⟨(i,s),by dsimp only; rw [ite_eq_left live,ht]; rfl⟩
    obtain ⟨⟨i',r',j'⟩,he⟩ := mem_selected.mp mem
    dsimp only at he
    split at he
    · rename_i flag
      obtain ⟨ei,er,ej⟩ := pair_eq (show r'.val < 512 by omega) (show r.val < 512 by omega)
        (show j'.val < 2^23 by omega) (show j.val < 2^23 by omega) (Option.some.inj he)
      rwa [ei,er,ej] at flag
    · cases he

theorem hint_decode (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (h : HintPins p (position g i)) :
    p.HintBitUnpack (hints p (position g i)) = some (flags p (position g i)) := by
  apply (hint_iff p hp _ _).mp
  refine ⟨(lengths p _).2.2.2.2.2.2,⟨_,h.endRow⟩,tag p (position g i),slot_ok hp h,?_⟩
  intro r j
  change (flags p (position g i))[r.val][j.val] = true ↔ _
  simp only [flags, Vector.getElem_ofFn]
  exact hint_match hp cap prod i h r j

end MldsaGkr.Bridge.Sets
