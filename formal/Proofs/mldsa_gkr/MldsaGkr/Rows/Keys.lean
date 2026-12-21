import MldsaGkr.Rows.Domains

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec

def kindShift (p : Params) := if p.k = 6 then 37 else 38

def key (p : Params) (v o s kind pos : Nat) :=
  v + 2^23*o + 2^32*s + 2^kindShift p*kind + 2^40*pos

theorem key_bound (p : Params) (hp : Wide p) (v o s kind pos : Nat)
    (hv : v < 2^23) (ho : o < 2^9) (hs : s < p.k*p.l) (hk : kind < 4)
    (hi : pos < 2^24) :
    key p v o s kind pos < 2^64 := by
  rcases hp with rfl | rfl <;> norm_num [key,kindShift,p65,p87] at hs ⊢ <;> omega

theorem batch_range (depth pos : Nat) (hd : depth ≤ 23) (hi : pos < 2^depth) :
    pos < 2^24 ∧ 17+depth ≤ 40 :=
  ⟨hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)),by omega⟩

theorem key_inj (p : Params) (hp : Wide p) (v o s k i v' o' s' k' i' : Nat)
    (hv : v < 2^23) (ho : o < 2^9) (hs : s < p.k*p.l) (hk : k < 4)
    (hv' : v' < 2^23) (ho' : o' < 2^9) (hs' : s' < p.k*p.l) (hk' : k' < 4)
    (eq : key p v o s k i = key p v' o' s' k' i') :
    v = v' ∧ o = o' ∧ s = s' ∧ k = k' ∧ i = i' := by
  rcases hp with rfl | rfl <;> norm_num [key,kindShift,p65,p87] at hs hs' eq <;> omega

-- The ordinal in the last three products is a public row coordinate.
def fields (i v ord y rank byte poly residue j : Nat) :=
  [(v,ord,i/512,1), (y,rank,0,2), (byte,poly,0,3),
   (residue,i%256,i/256,1), (j,i,0,2), (i%256,i/256,0,3)]

theorem field_ranges (p : Params) (hp : Wide p) (i v ord y rank byte poly residue j : Nat)
    (hv : v < 2^23) (ho : ord < 512) (hy : y < 256) (hn : rank < 64)
    (hb : byte < 256) (hp' : poly < 8) (hr : residue < 2^23) (hj : j < 256) :
    ∀ t ∈ (masks p).zip (fields i v ord y rank byte poly residue j), inside t.1 i = true →
      t.2.1 < 2^23 ∧ t.2.2.1 < 512 ∧ t.2.2.2.1 < p.k*p.l ∧ t.2.2.2.2 < 4 := by
  rcases hp with rfl | rfl <;>
    simp [masks, fields, inside, matrixLog, p65, p87] <;> omega

end MldsaGkr.Rows.Parametric
