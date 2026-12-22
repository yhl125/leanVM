import InnerProver.Pack.Install

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open PhysicalGadgets

def writeLevel (p : Position) (m : Nat) (a : Words) (h : Nat) :=
  let tr := p.transforms[m]!
  let a := writePlanes a tr.layers[h+1]! 23 (outputBase m h)
  writePlanes a tr.aux[h]! 26 (auxBase m h)

def writeBank (p : Position) (a : Words) :=
  (List.range' 0 13).foldl (fun w m => (List.range' 0 8).foldl (writeLevel p m) w) a

set_option maxRecDepth 4096 in
theorem pack_eq {x ws p} (e : position x = some (ws,p)) :
    pack x = (do
      let a ← allTables x p (raw x p ws) tables
      return writePlanes (writeBank p a) p.quotients 26 quotientBase) := by
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  simp only [pack,e,Option.bind_eq_bind,Option.bind_some,Std.Legacy.Range.forIn_eq_forIn_range',
    length,List.forIn_pure_yield_eq_foldl,pure_bind]
  apply congrArg (Option.bind (allTables x p (raw x p ws) tables))
  rfl

def progress (m h : Nat) : Zone → Prop
  | .layer i j | .aux i j => i.val < m ∨ i.val = m ∧ j.val < h
  | .quotient => False
  | _ => True

variable {x : Signed} {p : Position} {d : Decoded} {ws a : Words}

theorem level_done (rv : RecordValues x ws p d) (m : Fin 13) (h : Fin 8)
    (prev : Memory x p d ws a (progress m h)) :
    Memory x p d ws (writeLevel p m a h) (progress m (h.val+1)) := by
  obtain ⟨y,eq⟩ := transform rv m
  have s : p.transforms[m.val]!.layers[h.val+1]!.size = 256 := by
    rw [eq,show (trace y).layers[h.val+1]! = _ from trace_layer y h.succ]; simp
  have t : p.transforms[m.val]!.aux[h.val]!.size = 128 := by
    rw [eq]; simp [trace,getElem!_pos]
  have ly := prev.put (.layer m h) (write_done a _ 23 (outputBase m h 0) 256 (outputBase m h)
    s (by decide) (by decide) (by simp [outputBase,Nat.add_mod,Nat.mul_mod])
    (by intro c; unfold outputBase; omega) (by rw [prev.size]; exact (Zone.layer m h).bounds.2))
  have ax := ly.put (.aux m h) (write_done _ _ 26 (auxBase m h 0) 128 (auxBase m h)
    t (by decide) (by decide) (by simp [auxBase,Nat.add_mod,Nat.mul_mod])
    (by intro c; unfold auxBase; omega) (by rw [ly.size]; exact (Zone.aux m h).bounds.2))
  apply ax.weaken
  intro z
  cases z <;> simp [progress,Fin.ext_iff] <;> omega

theorem bank_done (rv : RecordValues x ws p d) (prev : Memory x p d ws a beforeNTT) :
    Memory x p d ws (writeBank p a) (progress 13 0) := by
  apply loop 0 a (fun k w => Memory x p d ws w (progress k 0))
  · exact prev.weaken (by intro z; cases z <;> simp [progress,beforeNTT])
  intro m w hw
  rw [Nat.zero_add]
  have step := loop (n:=8) (f:=writeLevel p m) 0 w
    (fun k v => Memory x p d ws v (progress m k)) hw
    (fun h v hv => by rw [Nat.zero_add]; exact level_done rv m h hv)
  apply step.weaken
  intro z
  cases z <;> simp [progress] <;> omega

theorem packed (rv : RecordValues x ws p d) (pos : position x = some (ws,p))
    (ok : GoodRows x p d) (start : Memory x p d ws ws (fun _ => False)) :
    ∃ v, pack x = some v ∧ Memory x p d ws v (fun _ => True) := by
  obtain ⟨a,e,mem⟩ := tables_done rv ok (raw_done rv start)
  have bank := bank_done rv mem
  have q := bank.put .quotient
    (write_done _ _ 26 1421312 1024 quotientBase rv.bank.len (by decide) (by decide) (by decide)
      (by intro c; rfl) (by rw [bank.size]; decide))
  rw [pack_eq pos,e]
  refine ⟨_,rfl,q.weaken ?_⟩
  intro z
  cases z <;> simp [progress]

end MldsaGkr.Prover.Pack
