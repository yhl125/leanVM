import InnerProver.Values.Position

namespace MldsaGkr.Prover.Values
open MLDSA.Spec Inputs Bridge.RejectionPrefix

def xaCount (s : ShakeStream) (u : Nat) := (acceptedPrefix s (min u 336)).length

theorem xa_bound (s : ShakeStream) (u : Nat) : xaCount s u < 512 :=
  hits_bound _ _ (min_le_right ..)

private theorem triple_eq (s : ShakeStream) (m u : Nat) (h : u < m) :
    (triples s m)[u]! = Bridge.MatrixRows.tripleAt s u := by
  induction m generalizing s u with
  | zero => omega
  | succ m ih =>
    cases u with
    | zero => rfl
    | succ u => exact ih (nextTriple s).2 u (by omega)

private theorem next_prefix {rho a c} (h : MatrixValues rho a c) (s : Fin 16)
    (u : Nat) (hu : u < 336) :
    let b := c[336*s.val+u]!
    let v := stream rho s
    acceptedPrefix v (u+1) = acceptedPrefix v u ++ if b < q then [(b : Zq)] else [] := by
  have eq : c[336*s.val+u]! = candidate (Bridge.MatrixRows.tripleAt (stream rho s) u) := by
    rw [Nat.mul_comm 336,(h.getC s ⟨u,hu⟩).1, ← triple_eq _ 336 _ hu,triples_at _ _ _ hu]
  dsimp only
  rw [Bridge.MatrixRows.prefix_step,decode_eq,eq]
  split <;> rfl

-- Each block resets the incoming ordinal. The final 176 rows use the sentinel q.
theorem MatrixValues.next {rho a c} (h : MatrixValues rho a c) (s : Fin 16) (u : Nat) :
    let b := if u < 336 then c[336*s.val+u]! else q
    let v := stream rho s
    xaCount v (u+1) = xaCount v u + (decide (b < q)).toNat := by
  dsimp only
  by_cases hu : u < 336
  · simp only [xaCount,min_eq_left (show u+1 ≤ 336 from hu),min_eq_left (le_of_lt hu),
      next_prefix h s u hu,List.length_append,hu,ite_true]
    split <;> simp_all
  · rw [xaCount,xaCount,min_eq_right (by omega),min_eq_right (by omega),ite_eq_right hu]
    simp

theorem RecordValues.xa {x ws p d} (h : RecordValues x ws p d) (s : Fin 16) (u : Fin 512)
    (ord : Nat) (inside : 0 < u.val → ord = xaCount (stream d.rho s) u.val) :
    (row x p .xa (512*s.val+u.val) ord).2 = xaCount (stream d.rho s) (u.val+1) := by
  have div : (512*s.val+u.val)/512 = s.val := by clear * - s u; omega
  have rem : (512*s.val+u.val)%512 = u.val := by clear * - s u; omega
  have e : (if u.val == 0 then 0 else ord) = xaCount (stream d.rho s) u.val := by
    by_cases hz : u.val = 0
    · simp [hz,xaCount,acceptedPrefix,triples]
    rw [ite_eq_right (by simpa using hz),inside (Nat.pos_of_ne_zero hz)]
  rw [h.matrix.next s u.val]
  unfold row
  dsimp only
  rw [div,rem,e]

theorem MatrixValues.hit {rho a c} (h : MatrixValues rho a c) (s : Fin 16)
    (u : Nat) (hu : u < 336) (hit : c[336*s.val+u]! < q)
    (early : xaCount (stream rho s) u < 256) :
    a[s.val*256+xaCount (stream rho s) u]! = c[336*s.val+u]! := by
  let v := stream rho s
  let b := c[336*s.val+u]!
  obtain ⟨ys,tail⟩ := Bridge.MatrixRows.prefix_tail v (u+1) 336 hu
  have step : acceptedPrefix v (u+1) = acceptedPrefix v u ++ [(b : Zq)] := by
    rw [next_prefix h s u hu,ite_eq_left hit]
  rw [step,List.append_assoc] at tail
  rw [h.matrix.2 s s.isLt _ early,recordsA]
  simp only [xaCount,min_eq_left (le_of_lt hu)] at early ⊢
  unfold v at tail
  rw [tail,getElem!_pos _ _ (by simp [early]),List.getElem_toArray,List.getElem_map,
    List.getElem_take,List.getElem_append_right le_rfl]
  simp only [Nat.sub_self,List.singleton_append,List.getElem_cons_zero,ZMod.val_natCast,
    b,Nat.mod_eq_of_lt hit]

end MldsaGkr.Prover.Values
