import InnerProver.Pack.Gates

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

theorem wires_eq {c d : Nat → Bool} (a n : Nat) (h : ∀ b < n, c (a+b) = d (a+b)) :
    wires c a n = wires d a n :=
  List.map_congr_left fun _ hb => h _ (List.mem_range.mp hb)

set_option maxHeartbeats 800000 in
theorem same_program (t : Table) {c d : Nat → Bool} (u : Nat → Bool)
    (e : ∀ b < t.primary, c b = d b) :
    template t c u = template t d u := by
  have hw (a n : Nat) (h : a+n ≤ t.primary) : wires c a n = wires d a n :=
    wires_eq _ _ fun b hb => e _ (by omega)
  cases t <;> simp only [Table.primary] at e hw
  all_goals simp (disch := decide) only [template,Rounding,Response,MatrixAccept,SampleChallenge,
    HintEnds,HintDecode,SparseBall,Gates.rd,Gates.zd,Gates.xa,Gates.sc,Gates.he,Gates.hd,Gates.sb,
    hw,e]

def Zeroes (a : Circuit Bool) := ∀ z ∈ a.eval.1, z = false

theorem point_of_aux {a : Circuit Bool} (h : Zeroes a) : ConstraintWiring.Pointwise a (aux a) := by
  induction a with
  | ret v => cases v; exact h
  | gate x y k ih =>
    rw [aux,ConstraintWiring.Pointwise]
    exact ⟨by cases x <;> cases y <;> rfl,ih _ h⟩

theorem read_of_aux (a : Circuit Bool) (c : Nat → Bool) (off n : Nat)
    (h : wires c off n = aux a) : a.read c off = a.eval := by
  induction a generalizing off n with
  | ret => rfl
  | gate x y k ih =>
    cases n with
    | zero => cases h
    | succ n =>
      have step : wires c off (n+1) = c off :: wires c (off+1) n := by
        simp only [wires,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
        congr 2; funext j; dsimp; congr 1; omega
      rw [step,aux,List.cons.injEq] at h
      rw [Program.read,h.1,Program.eval]
      exact ih _ _ _ h.2

theorem finish_word (a : Circuit UInt64) (cols : Words) (mask : UInt64)
    (h : ∀ v ∈ a.eval.1, v &&& mask = 0) :
    complete mask cols a = some (cols ++ (aux a).toArray) := by
  induction a generalizing cols with
  | ret v =>
    obtain ⟨zs,ps⟩ := v
    have e : zs.all (fun v => v &&& mask == 0) = true :=
      List.all_eq_true.mpr (fun z hz => beq_iff_eq.mpr (h z hz))
    simp [complete,e,aux]
  | gate x y k ih =>
    rw [complete,ih _ _ h,aux]
    congr 1
    apply Array.toList_inj.mp
    simp

def ord (p : Position) (d : Decoded) (t : Table) (r : Nat) : Nat :=
  match t with
  | .xa => xaCount (stream d.rho (Fin.ofNat 16 (r/512))) (r%512)
  | .sc => scCount p.ball r
  | _ => 0

def incoming (p : Position) (d : Decoded) (t : Table) (r v : Nat) :=
  (t ≠ .xa ∨ r%512 ≠ 0) → v = ord p d t r

def valueAt (x : Signed) (p : Position) (d : Decoded) (t : Table) (r : Nat) :=
  (row x p t r (ord p d t r)).1

def circuit (x : Signed) (p : Position) (d : Decoded) (t : Table) (r : Nat) :=
  template t (valueAt x p d t r).testBit (publicBit t r)

def entry (x : Signed) (p : Position) (d : Decoded) (t : Table) (r c : Nat) :=
  if c < t.primary then (valueAt x p d t r).testBit c
  else (aux (circuit x p d t r))[c-t.primary]!

private theorem reset (x : Signed) (p : Position) (r v w : Nat) (h : r%512 = 0) :
    (row x p .xa r v).1 = (row x p .xa r w).1 := by
  have e : (if r%512 == 0 then 0 else v) = (if r%512 == 0 then 0 else w) := by simp [h]
  let y := if r%512 < 336 then p.candidates[336*(r/512)+r%512]! else MLDSA.Spec.q
  exact congrArg (fun n : Nat => y+(n <<< 23)) e

theorem row_step {x ws p d} (h : RecordValues x ws p d) (t : Table) (r : Nat)
    (hr : r < t.height) (v : Nat) (hv : incoming p d t r v) :
    (row x p t r v).1 = valueAt x p d t r ∧ incoming p d t (r+1) (row x p t r v).2 := by
  constructor
  · by_cases e : t = .xa ∧ r%512 = 0
    · rw [e.1]; exact reset x p r v (ord p d .xa r) e.2
    · rw [hv (by by_cases a : t = .xa; exact .inr fun b => e ⟨a,b⟩; exact .inl a)]; rfl
  intro active
  cases t
  case xa =>
    change r < 8192 at hr
    let s : Fin 16 := ⟨r/512,by omega⟩
    let u : Fin 512 := ⟨r%512,by omega⟩
    have si : Fin.ofNat 16 (r/512) = s := by apply Fin.ext; simp [s]; omega
    have pre : 0 < u.val → v = xaCount (stream d.rho s) u.val := by
      intro hu
      rw [hv (.inr (Nat.ne_of_gt hu)),ord,si]
    have e := h.xa s u v pre
    rw [show 512*s.val+u.val = r by dsimp [s,u]; omega] at e
    rw [e,ord,show (r+1)/512 = r/512 by simp at active; omega,si,
      show (r+1)%512 = u.val+1 by simp at active; dsimp [u]; omega]
  case sc => rw [hv (by simp)]; exact sc_next ..
  all_goals rw [hv (by simp)]; rfl

theorem seed_ord (p : Position) (d : Decoded) (t : Table) : incoming p d t 0 0 := by
  cases t <;> simp [incoming,ord,scCount]

theorem aux_length (x : Signed) (p : Position) (d : Decoded) (t : Table) (r : Nat) :
    (aux (circuit x p d t r)).length = t.gates := by
  let c := (valueAt x p d t r).testBit
  let u := publicBit t r
  let f := fun v : Bool => v.toNat.toUInt64
  have e (g : Nat → Bool) : lsb 0 ∘ (f ∘ g) = g := by
    funext i
    exact (show ∀ b : Bool, lsb 0 (f b) = b by decide) (g i)
  have a := (transfer t (f ∘ c) (f ∘ u) 0 (by decide)).1
  rw [e,e] at a
  change (aux (template t c u)).length = _
  rw [← a,List.length_map,gate_count]

end MldsaGkr.Prover.Pack
