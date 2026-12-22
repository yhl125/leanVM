import InnerProver.Pack.Zones

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open PhysicalGadgets

variable {x : Signed} {p : Position} {d : Decoded} {ws a : Words} {done : Zone → Prop}

theorem Memory.bytes (h : Memory x p d ws a done) (u : Zone) (b : Array UInt8)
    (col : u.cols = 1) (align : u.base%64 = 0) (fit : 8*b.size ≤ u.rows)
    (data : ∀ j < u.rows, Zone.data x p d u 0 j = if j < 8*b.size then Zone.byteBit b j else false) :
    Memory x p d ws (putBytes a u.base b) (fun z => done z ∨ z = u) := by
  have bd := u.bounds.2
  rw [Zone.limit,col,Nat.mul_one] at bd
  have e := byte_set a u.base b align (by rw [h.size]; omega)
  apply h.put u (merge:=true)
  rw [col]
  refine ⟨⟨e.size,fun k hk hu => e.keep k hk (by rw [Nat.mul_one] at hu; omega)⟩,?_⟩
  intro c hc j hj
  dsimp only
  rw [show c = 0 by omega,Nat.mul_zero,Nat.add_zero,ite_eq_left (show 0 ≤ j ∧ j < u.rows from ⟨Nat.zero_le _,hj⟩),data j hj]
  split
  · next lt => exact e.read j lt
  · rw [e.keep _ (by rw [h.size]; omega) (by omega)]
    simp [combine]

def raw (x : Signed) (p : Position) (ws : Words) :=
  let a := putBytes ws 770048 x.pk.toArray
  let a := putBytes a 2396160 x.msg.toArray
  let a := putBytes a 524288 x.sig.toArray
  let a := putBytes a 1783296 (#[0,0] ++ x.msg.toArray)
  putBytes a 1318912 p.digits

def rawZone : Zone → Prop
  | .pk | .msg | .sig | .padded | .digits => True
  | _ => False

theorem raw_done (rv : RecordValues x ws p d) (h : Memory x p d ws ws (fun _ => False)) :
    Memory x p d ws (raw x p ws) rawZone := by
  have pk := h.bytes .pk x.pk.toArray rfl rfl (by simp [Zone.rows])
    (fun j hj => by rw [Vector.size_toArray,ite_eq_left (by exact hj)]; rfl)
  have msg := pk.bytes .msg x.msg.toArray rfl rfl (by simp [Zone.rows])
    (fun j hj => by rw [Vector.size_toArray,ite_eq_left (by exact hj)]; rfl)
  have sig := msg.bytes .sig x.sig.toArray rfl rfl (by simp [Zone.rows])
    (fun j hj => by rw [Vector.size_toArray,ite_eq_left (by exact hj)]; rfl)
  have pre := sig.bytes .padded (#[0,0] ++ x.msg.toArray) rfl rfl (by simp [Zone.rows])
    (fun j _ => by rw [Array.size_append,Vector.size_toArray]; rfl)
  have sz : p.digits.size = 768 := by rw [rv.digits]; exact digits_size _
  have dig := pre.bytes .digits p.digits rfl rfl (by simp [sz,Zone.rows])
    (fun j hj => by rw [sz,ite_eq_left (by exact hj)]; rfl)
  exact dig.weaken (fun z => by cases z <;> simp [rawZone])

def tables := [Table.rd, .zd, .xa, .sc, .sj, .sb, .hd, .he, .ah]
def beforeNTT : Zone → Prop
  | .layer .. | .aux .. | .quotient => False
  | _ => True

def allTables (x : Signed) (p : Position) (a : Words) (ts : List Table) :=
  forIn ts a fun t w => do
    let v ← tableWords w x p t
    return .yield v

theorem tables_done (rv : RecordValues x ws p d) (ok : GoodRows x p d)
    (h : Memory x p d ws a rawZone) :
    ∃ v, allTables x p a tables = some v ∧ Memory x p d ws v beforeNTT := by
  suffices ∀ ts a done, Memory x p d ws a done →
      ∃ v, allTables x p a ts = some v ∧
        Memory x p d ws v (fun z => done z ∨ ∃ t ∈ ts, z = .table t) by
    obtain ⟨v,e,m⟩ := this tables _ _ h
    refine ⟨v,e,m.weaken ?_⟩
    rintro (_|_|_|_|_|t|_|_|_) <;> simp [beforeNTT,rawZone]
    cases t <;> simp [tables]
  intro ts
  induction ts with
  | nil => exact fun a _ m => ⟨a,rfl,m.weaken (by simp)⟩
  | cons t ts ih =>
    intro a done m
    obtain ⟨u,e,s⟩ := table_done rv ok a m.size t
    obtain ⟨v,f,g⟩ := ih _ _ (m.put (.table t) s)
    refine ⟨v,?_,g.weaken ?_⟩
    · simp only [allTables,List.forIn_cons,e,Option.bind_eq_bind,Option.bind_some]; exact f
    rintro z (hz|⟨b,hb,rfl⟩)
    · exact .inl (.inl hz)
    rcases List.mem_cons.mp hb with rfl|lt
    · exact .inl (.inr rfl)
    · exact .inr ⟨_,lt,rfl⟩

theorem transform (rv : RecordValues x ws p d) (m : Fin 13) :
    ∃ y, p.transforms[m.val]! = trace y := by
  by_cases a : m.val < 4
  · exact ⟨_,rv.bank.src.z ⟨m,a⟩⟩
  by_cases b : m.val < 8
  · have e : p.transforms[4+(m.val-4)]! = _ := rv.bank.w ⟨m.val-4,by omega⟩ (by simp; omega)
    rw [show 4+(m.val-4) = m.val by omega] at e
    exact ⟨_,e⟩
  by_cases c : m.val < 12
  · have e : p.transforms[8+(m.val-8)]! = _ := rv.bank.src.t ⟨m.val-8,by omega⟩
    rw [show 8+(m.val-8) = m.val by omega] at e
    exact ⟨_,e⟩
  rw [show m.val = 12 by omega]
  exact ⟨_,rv.bank.src.c⟩

end MldsaGkr.Prover.Pack
