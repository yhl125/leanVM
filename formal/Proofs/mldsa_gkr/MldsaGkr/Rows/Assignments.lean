import MldsaGkr.Rows.HintRelation

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec

-- This list includes every allocated gate, even if no port consumes its output.
def products {A : Type} : Program Bool A → List Bool
  | .ret _ => []
  | .gate l r k => (l &&& r) :: products (k (l &&& r))

theorem forced {A : Type} (p : Program Bool A) (aux cs : List Bool) (a : A)
    (read : p.inspect aux = some (cs,a)) (ok : ∀ b ∈ cs, b = false) : aux = products p := by
  induction p generalizing aux cs with
  | ret =>
    cases aux with
    | nil => rfl
    | cons => cases read
  | gate l r k ih =>
    cases aux with
    | nil => cases read
    | cons b bs =>
      cases he : (k b).inspect bs with
      | none => simp [Program.inspect, he] at read
      | some x =>
        obtain ⟨ds,u⟩ := x
        simp only [Program.inspect, he, pure] at read
        obtain ⟨rfl,rfl⟩ := read
        have hb := ok _ List.mem_cons_self
        have eq : b = (l &&& r) := by cases b <;> cases l <;> cases r <;> simp_all +decide
        subst b
        exact congrArg (_ :: ·) (ih _ bs ds he fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem exact_aux (c : Circuit Bool) (aux : List Bool) (P : Ports Bool → Prop) :
    c.accepts aux P ↔ aux = products c ∧ (∀ b ∈ c.eval.1, b = false) ∧ P c.eval.2 := by
  rw [← Program.exists_accepts]
  have single (bs : List Bool) (h : c.accepts bs P) : bs = products c := by
    obtain ⟨cs,ps,res,ok,_⟩ := h
    cases hi : c.inspect bs with
    | none => simp [Circuit.residuals,hi] at res
    | some x =>
      obtain ⟨ands,zs,out⟩ := x
      simp [Circuit.residuals,hi] at res
      rw [← res.1] at ok
      exact forced _ _ _ _ hi fun b hb => ok b (List.mem_append_left _ hb)
  exact ⟨fun h => ⟨single aux h,aux,h⟩,fun ⟨e,bs,h⟩ => (e.trans (single bs h).symm).symm ▸ h⟩

theorem reject_hint (p : Params) (hp : Wide p) (raw : Bytes) :
    p.HintBitUnpack raw = none ↔ ¬∃ h, HintRows p raw h := by
  simp only [hint_iff p hp]
  cases p.HintBitUnpack raw <;> simp

theorem packet_slot (p : Params) (hp : Wide p) (raw : Bytes) (b : Bounds p raw)
    (s : Fin 128) (y py : UInt8) (lo hi : Limb) (aux : List Bool)
    (tag : Option (Nat × Nat))
    (wire : s.val < p.ω → y = raw[s.val]! ∧ py = if s.val = 0 then 0 else raw[s.val-1]!) :
    (packetOK (packetBits p raw s y py) lo hi ∧
      (hintRow p raw s y py).accepts aux (fun ps => tag = entry ps)) ↔
    (value (packetBits p raw s y py) = lo.val + 2^64 * hi.val ∧
      aux = products (hintRow p raw s y py) ∧ CellOK p raw s.val y.toNat py.toNat ∧
      tag = token p raw s.val raw[s.val]!.toNat) := by
  have len := (packet_length p hp raw s y py).2
  rw [packet_iff _ (by split at len <;> omega), exact_aux, ← Program.exists_accepts (hintRow p raw s y py) (fun ps => tag = entry ps), slot_iff p hp]
  by_cases live : s.val < p.ω
  · rw [(wire live).1]
  · simp [token, Nat.not_lt.mpr (b.2.trans (Nat.le_of_not_gt live))]

end MldsaGkr.Rows.Parametric
