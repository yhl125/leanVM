import MldsaGkr.Soundness.WholePrice
import MldsaGkr.Soundness.Nonce

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Verifier MldsaGkr.Proof.Protocol MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram

structure Occurrence where
  work : Nat
  draws : Nat
  numerator : Nat

structure Cursor where
  fees : List Nat
  level : Nat
  lastWork : Option Nat
  numerator : Nat

def Cursor.next (s : Schedule p) (x : Cursor) (op : Op) : Cursor :=
  let level := x.level + (if op = .query then 1 else 0)
  ⟨x.fees.tail,level,op.boundary,
    match x.fees with
    | f::_ => f
    | [] => levelCost s level (priceKey op)⟩

def currentRow (x : Cursor) (op : Op) (tail : List Op) : List Occurrence :=
  match x.lastWork,op.boundary with
  | some g,none => [⟨g,groupWidth (op::tail),x.numerator⟩]
  | _,_ => []

def rowsFrom (s : Schedule p) : Cursor → List Op → List Occurrence
  | _,[] => []
  | x,op::ops => currentRow x op ops ++ rowsFrom s (x.next s op) ops

def fullOps (s : Schedule p) := prefixOps p ++ [Op.draw] ++ whirOps (16+p) 0 (config s)
def first (s : Schedule p) (b : Nat) : Cursor := ⟨frontCosts p (max b s.ℓ₀),0,some 0,rootFee p (max b s.ℓ₀)⟩
def occurrences (s : Schedule p) (b : Nat) := rowsFrom s (first s b) (fullOps s)
/-- The sum of the used numerators, with one occurrence per group in transcript order. -/
def transcriptSum (s : Schedule p) (b : Nat) := ((occurrences s b).map Occurrence.numerator).sum

theorem frontCosts_length {p} (lo : 4≤p) (b : Nat) : (frontCosts p b).length=(prefixOps p).length := by
  simp only [frontCosts,prefixOps,List.length_append,coverLength lo,List.length_replicate]
  simp [reduce_cover,pairCosts,Tariff.copies,Nat.add_assoc]

def lastWork (h : List Ev) : Option Nat := match h.getLast? with
  | none => some 0 | some e => (EvOp e).boundary

theorem lastWork_iff {h} : (lastWork h).isSome = true ↔ Boundary h := by
  cases h using List.reverseRecOn with
  | nil => simp [lastWork,Boundary]
  | append_singleton h e => cases e <;> simp [lastWork,Boundary,EvOp,Op.boundary]

theorem lastWork_value (h : List Ev) : (lastWork h).getD 0 = grindBits h := by
  unfold lastWork grindBits
  cases h.getLast? with
  | none => rfl
  | some e => cases e <;> rfl

def atHistory (s : Schedule p) (h : List Ev) : Cursor :=
  ⟨(frontCosts p s.ℓ₀).drop h.length,queryCount h,lastWork h,
    charge s s.ℓ₀ h.length (queryCount h) (priceClass h)⟩

theorem cursor_nil (s : Schedule p) : atHistory s [] = first s s.ℓ₀ := by
  simp only [first,max_self]
  rfl

private theorem drop_next {xs : List Nat} {i} (fee : Nat) :
    (match xs.drop i with | a::_ => a | [] => fee) = if i < xs.length then xs.getD i 0 else fee := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih => cases i with
    | zero => simp
    | succ i => simpa using ih (i:=i)

theorem cursor_snoc {s : Schedule p} (lo : 4≤p) (h : List Ev) (e : Ev) :
    atHistory s (h++[e]) = (atHistory s h).next s (EvOp e) := by
  unfold atHistory Cursor.next
  simp only [List.length_append,List.length_singleton,queryCount,List.map_append,List.map_singleton,
    List.count_append,lastWork,List.getLast?_append_cons,List.getLast?_singleton,
    priceClass,drop_next,frontCosts_length lo,List.tail_drop]
  cases e <;> simp [charge,EvOp,Op.boundary,priceKey]

private theorem rows_suffix {s : Schedule p} (lo : 4≤p) (base events : List Ev) (tail : List Op) :
    rowsFrom s (atHistory s (base++events)) tail <:+
      rowsFrom s (atHistory s base) (events.map EvOp ++ tail) := by
  induction events generalizing base with
  | nil => simp
  | cons e es ih =>
    simpa only [List.append_assoc,List.singleton_append,cursor_snoc lo,List.map_cons,List.cons_append,List.nil_append,rowsFrom]
      using (ih (base++[e])).trans (List.suffix_append (currentRow (atHistory s base) (EvOp e)
        (es.map EvOp ++ tail)) (rowsFrom s (atHistory s (base++[e])) (es.map EvOp ++ tail)))

theorem aligned_group {n s d h q} (hh : Hdr n (depth n)) (hs : Checked (depth n) s)
    (reach : (program n s d).Reachable h) (boundary : Boundary h)
    (after : (program n s d).after h = some q) (starts : StartsGroup q) :
    ∃ (tail : List Op) (row : Occurrence), h.map EvOp ++ tail = fullOps s ∧
      Fits (fun _ => True) tail q ∧ row ∈ occurrences s s.ℓ₀ ∧ row.work = grindBits h ∧
      row.draws = groupWidth tail ∧ (cert n s d).ε h ≤ rawError row.numerator ∧
      ((cert n s d).D h → esc (cert n s d).D h q ≤ rawError row.numerator) := by
  obtain ⟨tail,eq,fit⟩ := (full_fits hs).history after
  change h.map EvOp ++ tail = fullOps s at eq
  obtain ⟨op,os,rfl,move⟩ : ∃ op os, tail = op::os ∧ op.boundary = none := by
    cases fit <;> simp [StartsGroup] at starts
    all_goals exact ⟨_,_,rfl,rfl⟩
  obtain ⟨g,last⟩ := Option.isSome_iff_exists.mp (lastWork_iff.mpr boundary)
  have bits : g=grindBits h := by simpa only [last,Option.getD_some] using lastWork_value h
  let x := atHistory s h
  have prev : x.lastWork=some g := last
  let r : Occurrence := ⟨g,groupWidth (op::os),x.numerator⟩
  have row : r ∈ rowsFrom s x (op::os) := by simp [rowsFrom,currentRow,prev,move,r]
  have suffix := rows_suffix (s:=s) (depth_ge n) [] h (op::os)
  simp only [List.nil_append,cursor_nil,eq] at suffix
  have price : (cert n s d).ε h ≤ rawError r.numerator := cert_charge hh hs reach boundary
  refine ⟨op::os,r,eq,fit,suffix.subset row,bits,rfl,price,fun failure => ?_⟩
  refine ((cert n s d).group reach boundary after ?_ failure).trans price
  cases q <;> simp_all [StartsGroup]

end MldsaGkr
