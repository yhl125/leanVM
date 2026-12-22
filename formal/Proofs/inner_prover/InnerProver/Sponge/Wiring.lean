import InnerProver.Sponge.Heap

namespace MldsaGkr.Prover.Sponge
open Bridge Bridge.StatementTree Bridge.PhysicalKeccak
open LeanVM.Protocol.KeccakGkr (roundsFrom)

variable {n : Shape} {g : Records.Stack n.size} {i : Fin n.size}

theorem matrix_loc {e b : Nat} (he : e < 16) (hb : b < count e) :
    loc e b % 8 = b ∧ loc e b / 8 = e := by
  rw [count,ite_eq_left he] at hb
  rw [loc_matrix he]
  omega

theorem next_wire (n : Shape) (g : Records.Stack n.size) (i : Fin n.size)
    {e b : Nat} (he : e < 22) (hb : b+1 < count e) (l : Nat) :
    wired n g i (loc e b) l = readWord n g i.val (iw (loc e (b+1)) l) ^^^
      block n g i (loc e (b+1)) l := by
  by_cases h : e < 16
  · obtain ⟨m,_⟩ := matrix_loc h (show b < count e by omega)
    obtain ⟨m',_⟩ := matrix_loc h hb
    rw [count,ite_eq_left h] at hb
    simp only [wired,block,m,m',ite_eq_left (by omega : b < 6),ite_eq_left (by omega : b < 5),
      ite_eq_left hb, Nat.succ_ne_zero,↓reduceIte,UInt64.xor_zero]
    rw [loc_matrix h,loc_matrix h,Nat.add_assoc]
  obtain ⟨ne,ge⟩ := loc_extra (Nat.le_of_not_lt h) b
  by_cases ball : e = 19
  · subst e
    have : b = 0 := by change b+1 < 2 at hb;omega
    subst b
    change readWord n g i.val (iw 79 l) = readWord n g i.val (iw 79 l) ^^^ 0
    rw [UInt64.xor_zero]
  have a : start e+b ≠ 9 ∧ start e+b ≠ 10 ∧ start e+b ≠ 17 ∧ start e+b ≠ 19 ∧
      start e+b ≠ 30 ∧ start e+b ≠ 31 ∧ start e+b ≠ 18 := by
    unfold start
    unfold count at hb
    split_ifs at * <;> omega
  simp only [wired,ne,ge, a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2,
    ↓reduceIte,Nat.add_assoc]
  rw [loc,ite_eq_right h]

theorem terminal_wire (n : Shape) (g : Records.Stack n.size) (i : Fin n.size)
    {e : Nat} (he : e < 22) (l : Fin 25)
    (eq : l.val < 4 → readWord n g i.val (tw 18 l.val) = readWord n g i.val (8192+l.val)) :
    (term (readWord n g i.val) e)[l.val] = wired n g i (loc e (count e-1)) l.val := by
  rw [term,Vector.getElem_ofFn]
  by_cases h : e < 16
  · have p := pos_count e
    obtain ⟨m,d⟩ := matrix_loc h (show count e-1 < count e by omega)
    rw [wired,m,d,count,ite_eq_left h]
    rfl
  have range : e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 ∨ e = 21 := by omega
  rcases range with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  change readWord n g i.val (tw 18 l.val) =
    readWord n g i.val (if l.val < 4 then 8192+l.val else tw 18 l.val)
  split
  · exact eq (by assumption)
  · rfl

structure BankEq (n : Shape) (g : Records.Stack n.size) (i : Fin n.size) (e : Nat) : Prop where
  first : ∀ b < count e, middle (readWord n g i.val) (loc e b) =
    roundsFrom 0 12 (input (readWord n g i.val) (loc e b))
  second : ∀ b < count e, ∀ l : Fin 25,
    (result (readWord n g i.val) (loc e b))[l.val] = wired n g i (loc e b) l.val
  head : ∀ l : Fin 25,
    readWord n g i.val (iw (loc e 0) l.val) = block n g i (loc e 0) l.val

theorem bank_eq {x : Signed} {d a : Wire} {e : Nat} (he : e < 22)
    (p : Local (readWord n g i.val) x d) (s : Stored (readWord n g i.val) e a)
    (matchBlock : ∀ b < count e, ∀ l, chunk e a b l = block n g i (loc e b) l) :
    BankEq n g i e := by
  refine ⟨s.first,?_,fun l => (s.head l).trans (matchBlock 0 (pos_count e) l.val)⟩
  intro b hb l
  by_cases next : b+1 < count e
  · rw [s.link b next, matchBlock _ next, next_wire _ _ _ he next]
  · rw [show b = count e-1 by omega,s.last]
    exact terminal_wire n g i he l (fun lt => check_out p lt)

theorem banks_to_equations (n : Shape) (g : Records.Stack n.size) (D : Digest)
    (banks : ∀ i : Fin n.size, ∀ e < 22, BankEq n g i e)
    (hd : ∀ l : Fin 4, readWord n g 0 (tw 21 l.val) = StatementHeap.packLE (fun j => D[8*l.val+j]!)) :
    Equations n g D := by
  have states (i : Fin n.size) (t : Fin 128) :
      state n g i t.val 0 = input (readWord n g i.val) t.val ∧
      state n g i t.val 1 = middle (readWord n g i.val) t.val := by
    simp only [state,SignatureHash.stateAt,Permutation.committedState,Nat.mod_eq_of_lt t.isLt]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,hd⟩
  · intro i t l
    obtain ⟨e,he,b,hb,h⟩ := covers t
    rw [(states i t).1,(states i t).2,← h,(banks i e he).first b hb]
  · intro i t l
    obtain ⟨e,he,b,hb,h⟩ := covers t
    rw [(states i t).2,← h]
    exact (banks i e he).second b hb l
  · intro i e l
    rw [head_loc]
    exact (banks i e.val e.isLt).head l

end MldsaGkr.Prover.Sponge
