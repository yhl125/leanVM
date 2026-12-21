import MldsaGkr.Bridge.Sets.Rows

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec Rows Rows.Parametric

-- Only selected leaves enter the multiset. Each omitted factor is one.
set_option genSizeOf false in
set_option genInjectivity false in
structure Token (p : Params) (P : Nat) where
  pos : Fin P
  kind : Fin 4
  channel : Fin (max 1 (p.k*p.l))
  ordinal : Fin 512
  val : Fin (2^23)

variable {p : Params} {P : Nat}

def encode (x : Token p P) : BitVec 64 :=
  BitVec.ofNat 64 (key p x.val x.ordinal x.channel x.kind x.pos)

theorem exact_keys (hp : Wide p) (cap : P ≤ 2^24) {a b : Multiset (Token p P)}
    (eq : a.map encode = b.map encode) : a = b := by
  have limit (x : Token p P) : x.channel.val < p.k*p.l := by
    have pos : 1 ≤ p.k*p.l := by rcases hp with rfl|rfl <;> decide
    simpa only [Nat.max_eq_right pos] using x.channel.isLt
  have read (x : Token p P) : (encode x).toNat = key p x.val x.ordinal x.channel x.kind x.pos := by
    rw [encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (key_bound p hp _ _ _ _ _
      x.val.isLt x.ordinal.isLt (limit x) x.kind.isLt (x.pos.isLt.trans_le cap))]
  refine Multiset.map_injective (f := encode) ?_ eq
  intro x y same
  have raw := (read x).symm.trans ((congrArg BitVec.toNat same).trans (read y))
  obtain ⟨a,b,c,d,e⟩ := key_inj p hp _ _ _ _ _ _ _ _ _ _ x.val.isLt x.ordinal.isLt
    (limit x) x.kind.isLt y.val.isLt y.ordinal.isLt (limit y) y.kind.isLt raw
  cases x; cases y
  congr <;> exact Fin.ext (by assumption)

def selected {α β : Type} [Fintype α] (f : α → Option β) := Finset.univ.val.filterMap f

theorem mem_selected {α β : Type} [Fintype α] {f : α → Option β} {b : β} :
    b ∈ selected f ↔ ∃ a, f a = some b := by
  simp [selected,Multiset.mem_filterMap]

def source (i : Fin P) (s : Fin (p.k*p.l)) (col : Col) : Token p P :=
  ⟨i,1,⟨s.val,s.isLt.trans_le (le_max_right ..)⟩,
    ⟨word col 23 9,word_lt ..⟩,⟨word col 0 23,word_lt ..⟩⟩

def address (s f : Nat) := f+256*s

def target (p : Params) (v : View) (i : Fin P) (s : Fin (p.k*p.l)) (f : Fin 256) : Token p P :=
  ⟨i,1,⟨s.val,s.isLt.trans_le (le_max_right ..)⟩,⟨f.val,by omega⟩,
    ⟨word (ah p v (address s f)) 0 23, word_lt ..⟩⟩

def pairToken (p : Params) (i : Fin P) (kind : Fin 4) (r y : Nat) : Token p P :=
  ⟨i,kind,⟨0,Nat.le_max_left 1 _⟩, Fin.ofNat 512 r, Fin.ofNat (2^23) y⟩

theorem pair_eq {i i' : Fin P} {k : Fin 4} {r r' y y' : Nat}
    (hr : r < 512) (hr' : r' < 512) (hy : y < 2^23) (hy' : y' < 2^23)
    (eq : pairToken p i k r y = pairToken p i' k r' y') :
    i = i' ∧ r = r' ∧ y = y' := by
  have ord := congrArg (fun a => a.ordinal.val) eq
  have val := congrArg (fun a => a.val.val) eq
  simp only [pairToken,Fin.val_ofNat,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr'] at ord
  simp only [pairToken,Fin.val_ofNat,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hy'] at val
  exact ⟨congrArg Token.pos eq,ord,val⟩

variable (p) (g : Stack P)

def matrixKeys := selected fun x : Fin P × Fin (p.k*p.l) × Fin 336 =>
  let (i,s,u) := x
  let v := position g i
  if matrixOn p v s u then some (source i s (xa p v s u)) else none

-- The matrix mask excludes the tail even if the row's emission bit is set.
theorem matrix_inactive {R : Type} [One R] (hp : Wide p) (s u : Nat) (lo : 336 ≤ u) (hi : u < 512)
    (em eff active h : Bool) (a b c d e f : R) :
    factors p (512*s+u) em eff active h [a,b,c,d,e,f] =
      factors p (512*s+u) false eff active h [1,b,c,d,e,f] := by
  rw [six_factors p hp, six_factors p hp]
  simp only [show (512*s+u)%512 = u by omega, Nat.not_lt.mpr lo, false_and, and_false, ite_false]

theorem matrix_keys_prefix (g' : Stack P)
    (same : ∀ i s, s < streams p → ∀ u < 336, xa p (position g i) s u = xa p (position g' i) s u) :
    matrixKeys p g = matrixKeys p g' := by
  apply congrArg selected
  funext ⟨i,s,u⟩
  dsimp only [matrixOn]
  rw [same i s s.isLt u u.isLt]

def outputKeys := selected fun x : Fin P × Fin (p.k*p.l) × Fin 256 =>
  some (target p (position g x.1) x.1 x.2.1 x.2.2)

def ballKeys := selected fun x : Fin P × Fin 264 =>
  let v := position g x.1
  if ballOn p v x.2 then some (pairToken p x.1 2 (rank p v x.2) (sampleByte p v x.2)) else none

def indexKeys := selected fun x : Fin P × Fin p.τ =>
  some (pairToken p x.1 2 x.2 (index (sj p (position g x.1) x.2)).val)

def hintKeys := selected fun x : Fin P × Fin 128 =>
  if x.2.val < p.ω then (tag p (position g x.1) x.2).map fun a => pairToken p x.1 3 a.1 a.2
  else none

def flagKeys := selected fun x : Fin P × Fin p.k × Fin 256 =>
  let (i,r,j) := x
  if rd p (position g i) (256*r.val+j.val) 23 then some (pairToken p i 3 r j) else none

structure Products : Prop where
  matrix : (matrixKeys p g).map encode = (outputKeys p g).map encode
  ball : (ballKeys p g).map encode = (indexKeys p g).map encode
  hint : (hintKeys p g).map encode = (flagKeys p g).map encode

variable {p g}

theorem matrix_match (hp : Wide p) (cap : P ≤ 2^24) (h : Products p g)
    (i : Fin P) (s : Fin (p.k*p.l)) (f : Fin 256) :
    let v := position g i
    ∃ u < 336, matrixOn p v s u ∧ word (xa p v s u) 23 9 = f.val ∧
      word (xa p v s u) 0 23 = word (ah p v (address s f)) 0 23 := by
  have mem : target p (position g i) i s f ∈ matrixKeys p g := by
    rw [exact_keys hp cap h.matrix]
    exact mem_selected.mpr ⟨(i,s,f),rfl⟩
  obtain ⟨⟨i',s',u⟩, eq⟩ := mem_selected.mp mem
  dsimp only at eq
  split at eq
  · rename_i sel
    have token := Option.some.inj eq
    have ei : i' = i := congrArg Token.pos token
    have es : s' = s := Fin.ext (congrArg (fun a => a.channel.val) token)
    subst i'; subst s'
    exact ⟨u.val,u.isLt,sel,congrArg (fun a => a.ordinal.val) token,
      congrArg (fun a => a.val.val) token⟩
  · cases eq

theorem ball_match (hp : Wide p) (cap : P ≤ 2^24) (h : Products p g)
    (i : Fin P) (u : Fin 264) (on : ballOn p (position g i) u) :
    let v := position g i
    rank p v u < p.τ ∧ sampleByte p v u = (index (sj p v (rank p v u))).val := by
  let v := position g i
  have mem : pairToken p i 2 (rank p v u) (sampleByte p v u) ∈ indexKeys p g := by
    rw [← exact_keys hp cap h.ball]
    exact mem_selected.mpr ⟨(i,u),ite_eq_left on⟩
  obtain ⟨⟨i',r⟩, eq⟩ := mem_selected.mp mem
  dsimp only at eq
  have tau : p.τ < 64 := by rcases hp with rfl|rfl <;> decide
  have hr : rank p v u < 64 := word_lt ..
  have hy : sampleByte p v u < 256 := word_lt ..
  obtain ⟨ei,er,ey⟩ := pair_eq (i := i') (i' := i) (show r.val < 512 by omega) (show rank p v u < 512 by omega)
    (show (index (sj p (position g i') r)).val < 2^23 by omega)
    (show sampleByte p v u < 2^23 by omega) (Option.some.inj eq)
  subst i'
  change rank p v u < p.τ ∧ sampleByte p v u = (index (sj p v (rank p v u))).val
  rw [← er]
  exact ⟨r.isLt,ey.symm⟩

theorem last_hit (hp : Wide p) (cap : P ≤ 2^24) (h : Products p g) (i : Fin P) :
    ∃ u : Fin 264, ballOn p (position g i) u ∧ rank p (position g i) u + 1 = p.τ := by
  have tau : 0 < p.τ ∧ p.τ < 64 := by rcases hp with rfl|rfl <;> decide
  let r : Fin p.τ := ⟨p.τ-1,by omega⟩
  let y := index (sj p (position g i) r)
  have mem : pairToken p i 2 r y ∈ ballKeys p g := by
    rw [exact_keys hp cap h.ball]
    exact mem_selected.mpr ⟨(i,r),rfl⟩
  obtain ⟨⟨i',u⟩,eq⟩ := mem_selected.mp mem
  dsimp only at eq
  split at eq
  · rename_i sel
    have hr : rank p (position g i') u < 64 := word_lt ..
    have hy : sampleByte p (position g i') u < 256 := word_lt ..
    obtain ⟨ei,er,_⟩ := pair_eq (show rank p (position g i') u < 512 by omega)
      (show r.val < 512 by omega) (show sampleByte p (position g i') u < 2^23 by omega)
      (show y.val < 2^23 by omega) (Option.some.inj eq)
    subst i'
    exact ⟨u,sel,by dsimp [r] at er; omega⟩
  · cases eq

end MldsaGkr.Bridge.Sets
