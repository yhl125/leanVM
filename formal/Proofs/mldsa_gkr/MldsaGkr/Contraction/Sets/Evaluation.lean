import MldsaGkr.Contraction.Sets.Transcript

namespace MldsaGkr.Contraction.Sets
open LeanVM.Parameters

def original (l : Lane) : Route E := ⟨reference l, refCall l, sequential, stored⟩
def compiledForms (l : Lane) : Route E := ⟨generated l, genCall l, unrolled, indexed⟩

theorem route_eq : compiledForms = original := by
  funext l
  have forms : (generated l : Eval E) = reference l :=
    funext fun m => funext (generator_correct l m)
  have runs : unrolled = sequential :=
    funext fun w => funext fun g => funext fun c => funext (run_addresses w g c)
  have trees : stored = indexed := funext fun c => funext (triangular_induction c)
  rw [compiledForms, original, forms, call_eq, runs, trees]

open LeanVM.Protocol.Verifier in
def project (mu msg : List E) :=
  sumE (msg.zipIdx.map fun (v,j) =>
    v * sumE ((mu.zip rmfeProject).filterMap fun (w,m) =>
      if m.testBit j then some w else none))

def fixedStep (l : Lane) (emit : Eval E) (p : Nat) (s d : Table E)
    (st : LayerState E) (x : Call) : LayerState E :=
  let a := x.here
  let msg := (window a.start.s 47).map s
  let r := LeanVM.Protocol.Verifier.keccakLayerPoint (d a.start.d)
  let mu := LeanVM.Protocol.Verifier.keccakInstanceWeights r
  let pack := (window a.pack.d st.pack.length).map d
  let v := quadratic s d a.pack (horner r msg) st.pack
  let args := args l x d
  let t := cubic s d a.localPt v args.left.length
  let z := s a.operands.s
  let left := s (a.operands.s+1)
  let y := s (a.operands.s+2)
  let tests := st.checks.tests ++ [(project st.mu msg,st.checks.claim),
    (t,st.outgoing.headD 0 * (mu.sum*z+left*y))]
  let claim := z + args.beta * (left + args.beta*y)
  let out := emit x.id args
  if x.id.selector then
    let lo := p-4
    let c := quadratic s d a.next claim ((pack.drop lo).take 10)
    ⟨⟨c,tests⟩,mu,pack.take lo ++ args.slot ++ pack.drop (lo+10),out⟩
  else ⟨⟨claim,tests⟩,mu,pack,out⟩

def runFamily (l : Lane) (route : Route E) (p : Nat) (s d : Table E)
    (start : Cursor) (f : Bool × Nat) : Cursor × Bundle E :=
  let k := p+f.2
  let w := if f.1 then 51 else 74
  let (stop,cs) := familyPlan l route.make p start f
  let top := live w ((window (start.d+k) (Nat.clog 2 w)).map d)
  let claim := ((List.range w).map top).sum
  let mu := (List.range 16).map (chi ((window start.d 4).map d))
  let pack := (window (start.d+4) (k-4)).map d
  let first := live w ((window (start.d+k+Nat.clog 2 w+1+(k-4)) (Nat.clog 2 w)).map d)
  let initial : LayerState E := ⟨⟨claim,[(claim,s start.s)]⟩,mu,pack,[dot w first top]⟩
  let st := cs.foldl (fixedStep l route.emit p s d) initial
  if f.1 then (stop, ⟨st,[st.checks.claim]⟩)
  else
    let targets := (window (stop.s-8) 8).map s
    let pt := (st.pack.drop (p-4+7)).take 3
    let lhs := dot 8 (chi pt) (fun j => targets.getD j 0)
    let tests := st.checks.tests ++ [(lhs,st.checks.claim)]
    (stop, ⟨{st with checks := ⟨st.checks.claim,tests⟩},targets⟩)

def observe (l : Lane) (route : Route E) (p : Nat) (s d : Table E) : Observation E :=
  let tr := transcript l route.expand p
  let roots := (s 7*s 8*s 9,s 10*s 11*s 12)
  let products := (forest l route.tree p).2.zipIdx.map fun (t,i) => evaluateTree s d (s (7+i)) t
  let start := tr.1.1.advance (keccakWords l p) 0
  let (stop,bs) := (families l).foldl (fun (c,bs) f =>
    let (next,b) := runFamily l route p s d c f
    (next,bs ++ [b])) (start, ([] : List (Bundle E)))
  ⟨tr,roots,products,stop,bs⟩

theorem observation_eq (l : Lane) (p : Nat) (s d : Table E) :
    observe l (compiledForms l) p s d = observe l (original l) p s d := by
  rw [route_eq]

theorem linear_boundary {α : Type} (l : Lane) (items : Observation E → Fin l.linearItems → α)
    (p : Nat) (s d : Table E) :
    List.ofFn (items (observe l (compiledForms l) p s d)) =
      List.ofFn (items (observe l (original l) p s d)) := by
  rw [observation_eq]

end MldsaGkr.Contraction.Sets
