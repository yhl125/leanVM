import MldsaGkr.Contraction.Transcript
import MldsaGkr.Schedule

/-! Common (unchanged) arithmetic consumes the two implementations of the public maps.
The result records both sides of every changed check, even after a false equation. -/
namespace MldsaGkr.Contraction

theorem count_profile (n : Nat) (hn : n ≤ 2^24) : profile (depth n) := by
  have hi := Nat.nextPowerOfTwo_le hn ⟨24,rfl⟩
  have nz : max 16 n.nextPowerOfTwo ≠ 0 := by omega
  exact ⟨(Nat.le_log2 nz).mpr (by omega), Nat.le_of_lt_succ
    ((Nat.log2_lt nz).mpr (by omega))⟩

variable {E : Type}

structure Arithmetic (E : Type) where
  project : List E → List E → E
  embed : E → List E

structure LayerState (E : Type) where
  checks : Checks E
  mu : List E
  pack : List E
  outgoing : List E

structure Bundle (E : Type) where
  last : LayerState E
  targets : List E

abbrev Eval (E : Type) := MapId → Args E → List E

structure Route (E : Type) where
  emit : Eval E
  make : MakeCall
  expand : Expand
  tree : Cursor → Nat → Tree

variable [Field E]

def original : Route E := ⟨reference,refCall,sequential,stored⟩
def compiledForms : Route E := ⟨generated,genCall,unrolled,indexed⟩

theorem route_eq : (compiledForms : Route E) = original := by
  have forms : (generated : Eval E) = reference :=
    funext fun m => funext (generator_correct m)
  have runs : unrolled = sequential :=
    funext fun w => funext fun g => funext fun c => funext (run_addresses w g c)
  have trees : stored = indexed := funext fun c => funext (triangular_induction c)
  rw [compiledForms, original, forms, call_eq, runs, trees]

def quadratic (s d : Table E) (start : Cursor) (c : E) (old : List E) :=
  old.zipIdx.foldl (fun v (r,i) =>
    normalize v r (d (start.d+i)) (s (start.s+2*i)) (s (start.s+2*i+1))) c

def cubic (s d : Table E) (start : Cursor) (c : E) (b : Nat) :=
  (List.range b).foldl (fun v i =>
    let x := d (start.d+i)
    let m := start.s+3*i
    let t := s (m+1)
    let u := s (m+2)
    s m + x*(v+t+u+x*(t+x*u))) c

def fixedStep (op : Arithmetic E) (emit : Eval E) (p : Nat) (s d : Table E)
    (st : LayerState E) (x : Call) : LayerState E :=
  let a := x.here
  let msg := (window a.start.s 47).map s
  let r := d a.start.d
  let mu := op.embed r
  let pack := (window a.pack.d st.pack.length).map d
  let v := quadratic s d a.pack (horner r msg) st.pack
  let args := x.args d
  let t := cubic s d a.localPt v args.left.length
  let z := s a.operands.s
  let l := s (a.operands.s+1)
  let y := s (a.operands.s+2)
  let tests := st.checks.tests ++ [(op.project st.mu msg,st.checks.claim),
    (t,st.outgoing.headD 0 * (mu.sum*z+l*y))]
  let claim := z + args.beta * (l + args.beta*y)
  let out := emit x.id args
  if x.id.selector then
    let lo := p-4
    let c := quadratic s d a.next claim ((pack.drop lo).take 10)
    ⟨⟨c,tests⟩,mu,pack.take lo ++ args.slot ++ pack.drop (lo+10),out⟩
  else ⟨⟨claim,tests⟩,mu,pack,out⟩

def runFamily (op : Arithmetic E) (route : Route E) (p : Nat) (s d : Table E)
    (start : Cursor) (f : Bool × Nat) : Cursor × Bundle E :=
  let k := p+f.2
  let w := if f.1 then 51 else 74
  let (stop,cs) := familyPlan route.make p start f
  let top := live w ((window (start.d+k) (Nat.clog 2 w)).map d)
  let claim := ((List.range w).map top).sum
  let mu := (List.range 16).map (chi ((window start.d 4).map d))
  let pack := (window (start.d+4) (k-4)).map d
  let first := live w ((window (start.d+k+Nat.clog 2 w+1+(k-4)) (Nat.clog 2 w)).map d)
  let initial : LayerState E := ⟨⟨claim,[(claim,s (start.s+1))]⟩,mu,pack,[dot w first top]⟩
  let st := cs.foldl (fixedStep op route.emit p s d) initial
  if f.1 then (stop, ⟨st,[st.checks.claim]⟩)
  else
    let targets := (window (stop.s-8) 8).map s
    let pt := (st.pack.drop (p-4+7)).take 3
    let lhs := dot 8 (chi pt) (fun j => targets.getD j 0)
    let tests := st.checks.tests ++ [(lhs,st.checks.claim)]
    (stop, ⟨{st with checks := ⟨st.checks.claim,tests⟩},targets⟩)

structure Observation (E : Type) where
  replayed : Replay × Replay
  roots : E × E
  products : List (Cursor × List E × Checks E)
  linearStart : Cursor
  bundles : List (Bundle E)

def observe (op : Arithmetic E) (route : Route E) (p k : Nat) (s d : Table E) : Observation E :=
  let tr := transcript route.expand p k
  let roots := (s 9*s 10*s 11,s 12*s 13*s 14)
  let products := (forest route.tree p).2.zipIdx.map fun (t,i) => evaluateTree s d (s (9+i)) t
  let start := tr.1.1.advance k 0
  let (stop,bs) := families.foldl (fun (c,bs) f =>
    let (next,b) := runFamily op route p s d c f
    (next,bs ++ [b])) (start, ([] : List (Bundle E)))
  ⟨tr,roots,products,stop,bs⟩

theorem observation_eq (op : Arithmetic E) (p k : Nat) (s d : Table E) :
    observe op compiledForms p k s d = observe op original p k s d := by
  rw [route_eq]

/-- All 685 items, including the 24 BF targets and the pointwise target, keep their original order. -/
theorem linear_boundary {α : Type} (items : Observation E → Fin 685 → α)
    (op : Arithmetic E) (p k : Nat) (s d : Table E) :
    List.ofFn (items (observe op compiledForms p k s d)) =
      List.ofFn (items (observe op original p k s d)) := by
  rw [observation_eq]

end MldsaGkr.Contraction
