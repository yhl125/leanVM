import MldsaGkr.Rows.Words
import MLDSA.Lemmas.ZEncoding.Bits

namespace MldsaGkr.Rows
namespace Program

variable {A B D : Type}

@[simp] theorem eval_pure [AndOp B] (x : A) : (pure x : Program B A).eval = x := rfl

@[simp] theorem eval_bind [AndOp B] (p : Program B A) (f : A → Program B D) :
    (p >>= f).eval = (f p.eval).eval := by
  induction p with
  | ret => rfl
  | gate l r k ih => exact ih (l &&& r)

@[simp] theorem eval_allocate [AndOp B] (p : Program B A) (mask : Nat) :
    (p.allocate mask).eval = p.eval := by
  induction p generalizing mask with
  | ret => rfl
  | gate l r k ih =>
    simp only [allocate]
    split <;> exact ih (l &&& r) _

theorem read_of_inspect [XorOp B] [AndOp B] (p : Program B A) (col : Nat → B)
    (i n : Nat) (cs : List B) (a : A) (h : p.inspect (wires col i n) = some (cs,a)) :
    p.read col i = a := by
  induction p generalizing i n cs with
  | ret u =>
    cases n with
    | zero => exact (Prod.mk.inj (Option.some.inj h)).2
    | succ n => simp [wires, List.range_succ_eq_map, inspect] at h
  | gate l r k ih =>
    cases n with
    | zero => cases h
    | succ n =>
      have hw : wires col i (n+1) = col i :: wires col (i+1) n := by
        simp only [wires, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        congr 2; funext j; dsimp; congr 1; lia
      rw [hw] at h
      cases he : (k (col i)).inspect (wires col (i+1) n) with
      | none => simp [inspect, he] at h
      | some pair =>
        obtain ⟨ds,u⟩ := pair
        simp [inspect, he] at h
        exact ih _ _ n ds (h.2 ▸ he)

private theorem inspect_good (p : Program Bool A) (a : A) :
    (∃ aux cs, p.inspect aux = some (cs,a) ∧ (∀ b ∈ cs, b = false)) ↔ p.eval = a := by
  induction p with
  | ret x =>
    constructor
    · rintro ⟨_ | ⟨b,bs⟩, cs, he, _⟩
      · exact (Prod.mk.inj (Option.some.inj he)).2
      · cases he
    · rintro rfl
      exact ⟨[], [], rfl, by simp⟩
  | gate l r k ih =>
    constructor
    · rintro ⟨_ | ⟨b,bs⟩, cs, he, hz⟩
      · cases he
      · cases hk : (k b).inspect bs with
        | none => simp [inspect, hk] at he
        | some pair =>
          obtain ⟨ds,u⟩ := pair
          simp only [inspect, hk, pure] at he
          obtain ⟨rfl,rfl⟩ := he
          have hb := hz _ List.mem_cons_self
          have eq : b = (l &&& r) := by cases b <;> cases l <;> cases r <;> simp_all +decide
          subst b
          exact (ih _).1 ⟨bs, ds, hk, fun x hx => hz _ (List.mem_cons_of_mem _ hx)⟩
    · intro h
      obtain ⟨bs,cs,he,hz⟩ := (ih (l &&& r)).2 h
      refine ⟨(l &&& r)::bs, false::cs, ?_, by simpa using hz⟩
      cases l <;> cases r <;> simp [inspect, he] <;> rfl

theorem exists_accepts (c : Circuit Bool) (P : Ports Bool → Prop) :
    (∃ aux, c.accepts aux P) ↔ (∀ b ∈ c.eval.1, b = false) ∧ P c.eval.2 := by
  constructor
  · rintro ⟨aux, cs, ps, he, hz, hp⟩
    cases hi : c.inspect aux with
    | none => simp [Circuit.residuals, hi] at he
    | some pair =>
      obtain ⟨as,zs,os⟩ := pair
      simp only [Circuit.residuals, hi, pure] at he
      obtain ⟨rfl,rfl⟩ := he
      rw [(inspect_good c _).1 ⟨aux, as, hi, fun x hx => hz x (List.mem_append_left _ hx)⟩]
      exact ⟨fun x hx => hz x (List.mem_append_right _ hx), hp⟩
  · rintro ⟨hz,hp⟩
    obtain ⟨aux,as,hi,ha⟩ := (inspect_good c c.eval).2 rfl
    refine ⟨aux, as ++ c.eval.1, c.eval.2, ?_, ?_, hp⟩
    · simp [Circuit.residuals, hi]
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro ha hz

end Program
end MldsaGkr.Rows
