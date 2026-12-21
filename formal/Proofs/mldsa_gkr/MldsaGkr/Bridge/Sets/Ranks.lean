import MldsaGkr.Bridge.Sets.Products

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.Parametric Rows Rows.Parametric
open BallPrefix (prefixBytes)

variable {p : Params} {v : View} {P : Nat} {g : Stack P}

def count (p : Params) (v : View) : Nat → Nat
  | 0 => 0
  | u+1 => let col := sc p v u
           value (port "nxt" ((challenge p col).read col 14).2)

theorem count_rank (h : Samplers p v) (u : Nat) (hu : u < 264) : count p v u = rank p v u := by
  have read (col : Col) : value (wires col 8 6) = word col 8 6 := by
    rw [word_bits, value_bits_lt _ _ (word_lt ..)]
  rw [rank,← read]
  cases u with
  | zero => rw [h.start,value_bits]; rfl
  | succ u => rw [h.step u (by omega)]; rfl

theorem count_step (hp : Wide p) (h : Samplers p v) (u : Nat) (hu : u < 264) :
    count p v u ≤ p.τ ∧
    (ballOn p v u ↔ count p v u < p.τ ∧ sampleByte p v u ≤ 256-p.τ+count p v u) ∧
    count p v (u+1) = count p v u + (if ballOn p v u then 1 else 0) ∧
    count p v (u+1) ≤ p.τ := by
  obtain ⟨b,next⟩ := challenge_counts p hp _ (fun u hu => h.challengeRows u (by omega)) h.start h.step u hu
  obtain ⟨eff,_,lim,_⟩ := challenge_ports p hp _ (h.challengeRows u (by omega)) b
  rw [count_rank h u hu,count]
  dsimp only [ballOn,rank,sampleByte]
  rw [next,eff]
  refine ⟨b,?_,?_,lim⟩
  · simp [eligible]
  · cases eligible p (word (sc p v u) 8 6) (word (sc p v u) 0 8) <;> simp

theorem monotone_count (hp : Wide p) (h : Samplers p v) (a b : Nat) (le : a ≤ b) (hb : b ≤ 264) :
    count p v a ≤ count p v b := by
  induction b, le using Nat.le_induction with
  | base => exact le_rfl
  | succ b le ih =>
    rw [(count_step hp h b hb).2.2.1]
    exact (ih (by omega)).trans (Nat.le_add_right ..)

theorem complete_count (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (h : Samplers p (position g i)) : count p (position g i) 264 = p.τ := by
  obtain ⟨u,on,last⟩ := last_hit hp cap prod i
  have ge := monotone_count hp h (u.val+1) 264 u.isLt le_rfl
  rw [(count_step hp h u.val u.isLt).2.2.1, ite_eq_left on, count_rank h u.val u.isLt, last] at ge
  exact le_antisymm (count_step hp h 263 (by decide)).2.2.2 ge

theorem unique_rank (hp : Wide p) (h : Samplers p v) (u t : Fin 264)
    (a : ballOn p v u) (b : ballOn p v t) (eq : rank p v u = rank p v t) : u = t := by
  have strict (x y : Fin 264) (on : ballOn p v x) (lt : x < y) : rank p v x < rank p v y := by
    have le := monotone_count hp h (x.val+1) y.val lt y.isLt.le
    rw [(count_step hp h x x.isLt).2.2.1,ite_eq_left on,count_rank h x x.isLt,
      count_rank h y y.isLt] at le
    exact le
  rcases lt_trichotomy u t with hlt|same|hgt
  · exact False.elim ((strict u t a hlt).ne eq)
  · exact same
  · exact False.elim ((strict t u b hgt).ne eq.symm)

theorem prefix_get (s : ShakeStream) (len i : Nat) (hi : i < len) :
    (prefixBytes s len)[i]! = (advance s i).next.1 := by
  induction i generalizing s len with
  | zero => cases len with
    | zero => omega
    | succ => rfl
  | succ i ih =>
    cases len with
    | zero => omega
    | succ len =>
      simpa only [prefixBytes,List.getElem!_cons_succ,advance] using ih s.next.2 len (by omega)

def cursor (p : Params) (v : View) (u : Nat) := advance (initial p v) (8+u)

theorem cursor_succ (u : Nat) : cursor p v (u+1) = (cursor p v u).next.2 := by
  have step (s : ShakeStream) (i : Nat) : advance s (i+1) = (advance s i).next.2 := by
    induction i generalizing s with
    | zero => rfl
    | succ i ih => exact ih s.next.2
  exact step _ (8+u)

theorem cursor_byte (hp : Wide p) (rounds : Rounds p v) (h : Samplers p v)
    (u : Nat) (hu : u < 264) : (cursor p v u).next.1.toNat = sampleByte p v u := by
  rw [h.bytes u hu,ball_eq hp rounds h.ball _ (by omega),prefix_get _ _ _ (by omega)]
  rfl

theorem sign_eq (hp : Wide p) (rounds : Rounds p v) (h : Samplers p v)
    (r : Nat) (hr : r < p.τ) :
    signValue (BytesToBits (signHead (ct p v)).1) r = if sj p v r 8 then -1 else 1 := by
  obtain ⟨_,bound,eq⟩ := sign_bits p (admissible hp) (ct p v) r hr
  change _ = if (SHAKE256 (ct p v) 8)[r/8]!.toNat.testBit (r%8) then -1 else 1 at eq
  have head : SHAKE256 (ct p v) 8 = ((initial p v).squeeze 8).1 := by unfold initial; rfl
  rw [eq,h.signs r hr,signBit,ball_eq hp rounds h.ball _ (by omega),
    head,squeeze_read,prefix_get _ _ _ bound,prefix_get _ _ _ (by omega)]

end MldsaGkr.Bridge.Sets
