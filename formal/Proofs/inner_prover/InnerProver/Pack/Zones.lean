import InnerProver.Pack.WritePlanes

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open PhysicalGadgets

inductive Zone where
  | pk | msg | sig | padded | digits | table (t : Table)
  | layer (m : Fin 13) (h : Fin 8) | aux (m : Fin 13) (h : Fin 8) | quotient

namespace Zone

def base : Zone → Nat
  | pk => 770048 | msg => 2396160 | sig => 524288 | padded => 1783296 | digits => 1318912
  | table t => t.base
  | layer m h => outputBase m h 0
  | aux m h => auxBase m h 0
  | quotient => quotientBase 0

def rows : Zone → Nat
  | pk => 10496 | msg => 256 | sig => 19360 | padded => 320 | digits => 6144
  | table t => t.height | layer .. => 256 | aux .. => 128 | quotient => 1024

def cols : Zone → Nat
  | table t => count t | layer .. => 23 | aux .. | quotient => 26 | _ => 1

def limit (z : Zone) := z.base + z.rows*z.cols

theorem bounds (z : Zone) : 524288 ≤ z.base ∧ z.limit ≤ 64*43026 := by
  cases z with
  | table t => exact ⟨(table_bounds t).2.2.1,(table_bounds t).2.1⟩
  | _ => first | decide | simp only [limit,base,rows,cols,outputBase,auxBase]; omega

set_option maxHeartbeats 2000000 in
theorem apart (u v : Zone) : u = v ∨ u.limit ≤ v.base ∨ v.limit ≤ u.base := by
  cases u <;> cases v <;> try (first | exact .inl rfl | exact .inr (.inl (by decide)) | exact .inr (.inr (by decide)))
  all_goals try cases ‹Table›
  all_goals try cases ‹Table›
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl (by decide))
    | exact .inr (.inr (by decide))
    | simp [limit,base,rows,cols,outputBase,auxBase,quotientBase,count,views,
        Table.height,Table.base,Table.primary,Table.gates]
  all_goals omega

def byteBit (a : Array UInt8) (j : Nat) := a[j/8]!.toNat.testBit (j%8)

def data (x : Signed) (p : Position) (d : Decoded) : Zone → Nat → Nat → Bool
  | pk, _, j => byteBit x.pk.toArray j
  | msg, _, j => byteBit x.msg.toArray j
  | sig, _, j => byteBit x.sig.toArray j
  | padded, _, j => if j < 272 then byteBit (#[0,0] ++ x.msg.toArray) j else false
  | digits, _, j => byteBit p.digits j
  | table t, c, j => source x p d t c j
  | layer m h, c, j => polyBit (p.transforms[m.val]!.layers[h.val+1]!) c j
  | aux m h, c, j => polyBit (p.transforms[m.val]!.aux[h.val]!) c j
  | quotient, c, j => polyBit p.quotients c j

end Zone

structure Memory (x : Signed) (p : Position) (d : Decoded) (ws a : Words) (done : Zone → Prop) : Prop where
  size : a.size = 43026
  low : ∀ k < 524288, atBit a k = atBit ws k
  read : ∀ (z : Zone) c, c < z.cols → ∀ j, j < z.rows →
    let bit := atBit a (z.base+z.rows*c+j)
    (bit = false ∧ ¬done z) ∨ bit = z.data x p d c j

variable {x : Signed} {p : Position} {d : Decoded} {ws a b : Words} {done : Zone → Prop}

theorem Memory.weaken (h : Memory x p d ws a done) {q : Zone → Prop} (f : ∀ z, q z → done z) :
    Memory x p d ws a q := by
  refine ⟨h.size,h.low,fun z c hc j hj => ?_⟩
  exact (h.read z c hc j hj).imp_left (fun e => ⟨e.1,mt (f z) e.2⟩)

theorem Memory.put (h : Memory x p d ws a done) (u : Zone) {merge : Bool}
    (e : Stripe a b u.base u.rows u.cols 0 u.rows merge (Zone.data x p d u)) :
    Memory x p d ws b (fun z => done z ∨ z = u) := by
  have ha := h.size
  have bu := u.bounds
  refine ⟨e.size.trans ha,fun k hk => (e.keep k (by omega) (.inl (by omega))).trans (h.low k hk),?_⟩
  intro z c hc j hj
  have old := h.read z c hc j hj
  dsimp only at old ⊢
  by_cases eq : z = u
  · subst z
    right
    rw [e.get hc hj]
    rcases old with ⟨h0,_⟩ | heq
    · simp [combine,h0]
    · rw [heq]; cases merge <;> simp [combine]
  · have bv := z.bounds
    have bd : z.base+z.rows*c+j < z.limit := in_stripe hc hj
    have sep := (z.apart u).resolve_left eq
    unfold Zone.limit at bv bd sep
    rw [e.keep _ (by omega) (by omega)]
    simpa only [eq,or_false] using old

end MldsaGkr.Prover.Pack
