import InnerProver.Values.All

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.PhysicalKeccak Bridge.StatementTree
open Bridge.SignatureHash (slot)

-- The extra two slots per group of eight form one logical range of 32.
def start (e : Nat) :=
  if e ≤ 16 then 0 else if e = 17 then 10 else if e = 18 then 11
  else if e = 19 then 18 else if e = 20 then 20 else 31

def count (e : Nat) :=
  if e < 16 then 6 else if e = 16 then 10 else if e = 17 then 1
  else if e = 18 then 7 else if e = 19 then 2 else if e = 20 then 11 else 1

def loc (e b : Nat) := if e < 16 then 8*e+b else slot (start e+b)
def rate (e : Nat) := if e < 16 then 168 else 136
def call (w : Words) (e : Nat) (a : Wire) := sponge w e (start e) (count e) a

theorem pos_count (e : Nat) : 0 < count e := by unfold count; split_ifs <;> decide

theorem bounds {e b : Nat} (he : e < 22) (hb : b < count e) :
    (if e < 16 then b < 6 else start e+b < 32) ∧ loc e b < 128 := by
  unfold count at hb
  unfold loc start slot
  split_ifs at * <;> omega

theorem loc_unique {e f b c : Nat} (he : e < 22) (hf : f < 22)
    (hb : b < count e) (hc : c < count f) (eq : loc e b = loc f c) :
    e = f ∧ b = c := by
  have le := (bounds he hb).1
  have lf := (bounds hf hc).1
  unfold loc slot at eq
  split_ifs at eq le lf <;> try omega
  have : start e + b = start f + c := by omega
  unfold start at this
  unfold count at hb hc
  split_ifs at * <;> omega

theorem loc_extra {e : Nat} (he : 16 ≤ e) (b : Nat) :
    ¬loc e b % 8 < 6 ∧ group (loc e b) = start e+b := by
  simp only [loc, ite_eq_right (Nat.not_lt.mpr he), slot, group]
  omega

theorem loc_matrix {e : Nat} (he : e < 16) (b : Nat) : loc e b = 8*e+b :=
  ite_eq_left he

theorem head_loc (e : Fin 22) : headSlot e = loc e.val 0 := by revert e; decide +kernel

theorem covers (t : Fin 128) : ∃ e < 22, ∃ b < count e, loc e b = t.val := by
  by_cases h : t.val%8 < 6
  · refine ⟨t.val/8,by omega,t.val%8,?_,?_⟩
    · simpa [count, show t.val/8 < 16 by omega] using h
    · rw [loc_matrix (by omega)]; omega
  let k := group t.val
  have hk : k < 32 := by unfold k group; omega
  have eq : slot k = t.val := by unfold slot k group; omega
  rw [← eq]
  suffices ∃ e, 16 ≤ e ∧ e < 22 ∧ start e ≤ k ∧ k < start e + count e by
    obtain ⟨e,h1,h2,h3,h4⟩ := this
    exact ⟨e,h2,k-start e,by omega,by rw [loc,ite_eq_right (by omega),Nat.add_sub_of_le h3]⟩
  by_cases a : k < 10
  · exact ⟨16,by decide,by decide,Nat.zero_le _,a⟩
  by_cases b : k < 11
  · exact ⟨17,by decide,by decide,Nat.le_of_not_lt a,b⟩
  by_cases c : k < 18
  · exact ⟨18,by decide,by decide,Nat.le_of_not_lt b,c⟩
  by_cases d : k < 20
  · exact ⟨19,by decide,by decide,Nat.le_of_not_lt c,d⟩
  by_cases f : k < 31
  · exact ⟨20,by decide,by decide,Nat.le_of_not_lt d,f⟩
  exact ⟨21,by decide,by decide,Nat.le_of_not_lt f,hk⟩

theorem iw_bounds {t l : Nat} (ht : t < 128) (hl : l < 50) : iw t l < 6400 := by
  unfold iw; omega

theorem tw_bounds {e l : Nat} (he : e < 22) (hl : l < 25) :
    6400 ≤ tw e l ∧ tw e l < 8192 := by unfold tw; omega

theorem iw_unique {t u l j : Nat} (ht : t < 128) (hu : u < 128)
    (eq : iw t l = iw u j) : t = u ∧ l = j := by unfold iw at eq; omega

theorem tw_unique {e f l j : Nat} (he : e < 22) (hf : f < 22) (hl : l < 25) (hj : j < 25)
    (eq : tw e l = tw f j) : e = f ∧ l = j := by
  have h := iw_unique (t := (25*e+l)/14) (u := (25*f+j)/14)
    (l := 50+(25*e+l)%14) (j := 50+(25*f+j)%14) (by omega) (by omega) eq
  omega

def Touch (e j : Nat) : Prop :=
  (∃ b < count e, ∃ l < 50, j = iw (loc e b) l) ∨ ∃ l < 25, j = tw e l

theorem touch_lt {e j : Nat} (he : e < 22) (h : Touch e j) : j < 8192 := by
  rcases h with ⟨b,hb,l,hl,rfl⟩|⟨l,hl,rfl⟩
  · exact lt_trans (iw_bounds (bounds he hb).2 hl) (by decide)
  exact (tw_bounds he hl).2

theorem disjoint {e f j : Nat} (he : e < 22) (hf : f < 22) (ne : e ≠ f) (a : Touch e j) :
    ¬Touch f j := by
  intro d
  rcases a with ⟨b,hb,l,hl,rfl⟩|⟨l,hl,rfl⟩ <;>
    rcases d with ⟨c,hc,k,hk,h⟩|⟨k,hk,h⟩
  · exact ne (loc_unique he hf hb hc (iw_unique (bounds he hb).2 (bounds hf hc).2 h).1).1
  · have := iw_bounds (bounds he hb).2 hl
    have := (tw_bounds hf hk).1
    omega
  · have := iw_bounds (bounds hf hc).2 hk
    have := (tw_bounds he hl).1
    omega
  · exact ne (tw_unique he hf hl hk h).1

end MldsaGkr.Prover.Sponge
