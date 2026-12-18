import MldsaGkr.Contraction
import MldsaGkr.Verifier.Gadget

/-! Instantiate the contraction lemmas and account for the two deleted nonces before the forest,
    the terminal before the first coefficient block and raw t before the RMFE map.
    Addresses are expanded cells. Keccak and WHIR keep their own replay. -/
namespace MldsaGkr.Security128.Contract

open LeanVM.Parameters MldsaGkr.Contraction
set_option maxHeartbeats 2000000

theorem field_size : Fintype.card E = 2^192 := LeanVM.Protocol.card_E

theorem maps : publicMaps.length = 21 ∧ publicMaps.Nodup ∧
    (families.flatMap fun f => familyMaps f.1).length = 37 :=
  ⟨inventory.1, inventory.2.1, by decide +kernel⟩

theorem map_identity (m : MapId) (v : Args E) :
    Contraction.generated m v = reference m v := generator_correct m v

/-- The original conditional theorem is polymorphic, including its reverse direction. -/
theorem single_program192 {X : Type} (g : Program E)
    (vm : Machine E X) (h : Implements g vm) :
    (∀ n, 1 ≤ n → n ≤ 2^24 → LC g vm n) ∧ NC g vm ∧
    (∀ a, vm.enough g.image a →
      ((executes g vm a ∧ vm.checkRoot g.image a) ↔
       (verifyNode g original a ∧ finalCheck g a))) :=
  single_program g vm h

def noWork (rs : List Run) := rs.map fun r => {r with grind := 0}

def transcript (expand : Expand) (p keccakWords : Nat) : Replay × Replay :=
  let pre := replay expand ⟨0,0⟩ (noWork (frontRuns p))
  (pre, replay expand (pre.1.advance keccakWords 0) (noWork (backRuns p)))

theorem transcript_addresses (p keccakWords : Nat) :
    transcript unrolled p keccakWords = transcript sequential p keccakWords := by
  rw [show unrolled = sequential from
    funext fun w => funext fun g => funext fun c => funext (run_addresses w g c)]

/-- Equality of ordered reads gives the same absorptions, grind checks and cached draws
even for a state machine that stops at its first failure. -/
theorem replay_order {σ : Type} (step : σ → Draw → σ)
    (keccak whir : Cursor → σ → σ) (seed : σ) (p k : Nat) :
    let run := fun e =>
      let (a,b) := transcript e p k
      let middle := keccak a.1 (a.2.foldl step seed)
      whir b.1 (b.2.foldl step middle)
    run unrolled = run sequential := by
  dsimp only
  rw [transcript_addresses]

def forest (tree : Cursor → Nat → Tree) (p : Nat) :=
  MldsaGkr.Verifier.Data.productRhos.foldl (fun (c,ts) ρ =>
    let t := tree c (p+ρ)
    (t.next, ts ++ [t])) ((⟨13,p+17⟩ : Cursor), ([] : List Tree))

theorem six_trees (p : Nat) : forest stored p = forest indexed p := by
  rw [show stored = indexed from funext fun c => funext (triangular_induction c)]

def fixedRef (q b : Nat) (c : Cursor) : Fixed :=
  let pack := c.advance 47 1
  let loc := pack.advance (2*q) q
  let triple := loc.advance (3*b) b
  ⟨c,pack,loc,triple,triple.advance 3 1⟩

def fixedGen (q b : Nat) (c : Cursor) : Fixed :=
  ⟨c, ⟨c.s+47,c.d+1⟩, ⟨c.s+47+2*q,c.d+1+q⟩,
    ⟨c.s+47+2*q+3*b,c.d+1+q+b⟩, ⟨c.s+50+2*q+3*b,c.d+2+q+b⟩⟩

theorem fixed_addresses (q b : Nat) (c : Cursor) : fixedGen q b c = fixedRef q b c := by
  simp only [fixedRef, fixedGen, Cursor.advance, Fixed.mk.injEq, Cursor.mk.injEq, true_and]
  omega

def genCall := call fixedGen (·.advance 20 10)
def refCall := call fixedRef selectorRef

theorem call_eq : genCall = refCall := by
  have f : fixedGen = fixedRef :=
    funext fun q => funext fun b => funext (fixed_addresses q b)
  have s : (fun c : Cursor => c.advance 20 10) = selectorRef := funext selector_addresses
  rw [genCall, refCall, f, s]

def familyPlan (make : MakeCall) (p : Nat) (start : Cursor) (f : Bool × Nat) :=
  let k := p+f.2
  let bits := k+(if f.1 then 6 else 7)
  let first := start.advance 1 bits
  let (last,calls) := (familyMaps f.1).reverse.foldl (fun (c,cs) m =>
    let x := make (k-4) m c
    (x.afterSlot,cs ++ [x])) (first, ([] : List Call))
  (last.advance (if f.1 then 0 else 8) 0,calls)

def plan (make : MakeCall) (p : Nat) (start : Cursor) :=
  families.foldl (fun (c,cs) f =>
    let (stop,more) := familyPlan make p c f
    (stop,cs ++ more)) (start, ([] : List Call))

theorem plan_addresses (p : Nat) (start : Cursor) :
    plan genCall p start = plan refCall p start := by rw [call_eq]

theorem all_calls (p : Nat) (start : Cursor) (d : Nat → E) :
    ((plan genCall p start).2.map fun x => Contraction.generated x.id (x.args d)) =
    ((plan refCall p start).2.map fun x => reference x.id (x.args d)) := by
  rw [plan_addresses]
  exact List.map_congr_left fun x _ => generator_correct ..

def original : Route E := ⟨reference,refCall,sequential,stored⟩
def compiledForms : Route E := ⟨Contraction.generated,genCall,unrolled,indexed⟩

theorem route_eq : compiledForms = original := by
  have forms : (Contraction.generated : Eval E) = reference :=
    funext fun m => funext (generator_correct m)
  have runs : unrolled = sequential :=
    funext fun w => funext fun g => funext fun c => funext (run_addresses w g c)
  have trees : stored = indexed := funext fun c => funext (triangular_induction c)
  rw [compiledForms, original, forms, call_eq, runs, trees]

def fixedStep (op : Arithmetic E) (emit : Eval E) (p : Nat) (s d : Table E)
    (st : LayerState E) (x : Call) : LayerState E :=
  let a := x.here
  let msg := (window a.start.s 47).map s
  let r := LeanVM.Protocol.Verifier.keccakLayerPoint (d a.start.d)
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
  let initial : LayerState E := ⟨⟨claim,[(claim,s start.s)]⟩,mu,pack,[dot w first top]⟩
  let st := cs.foldl (fixedStep op route.emit p s d) initial
  if f.1 then (stop, ⟨st,[st.checks.claim]⟩)
  else
    let targets := (window (stop.s-8) 8).map s
    let pt := (st.pack.drop (p-4+7)).take 3
    let lhs := dot 8 (chi pt) (fun j => targets.getD j 0)
    let tests := st.checks.tests ++ [(lhs,st.checks.claim)]
    (stop, ⟨{st with checks := ⟨st.checks.claim,tests⟩},targets⟩)

def observe (op : Arithmetic E) (route : Route E) (p k : Nat) (s d : Table E) : Observation E :=
  let tr := transcript route.expand p k
  let roots := (s 7*s 8*s 9,s 10*s 11*s 12)
  let products := (forest route.tree p).2.zipIdx.map fun (t,i) => evaluateTree s d (s (7+i)) t
  let start := tr.1.1.advance k 0
  let (stop,bs) := families.foldl (fun (c,bs) f =>
    let (next,b) := runFamily op route p s d c f
    (next,bs ++ [b])) (start, ([] : List (Bundle E)))
  ⟨tr,roots,products,stop,bs⟩

theorem observation_eq (op : Arithmetic E) (p k : Nat) (s d : Table E) :
    observe op compiledForms p k s d = observe op original p k s d := by
  rw [route_eq]

/-- No additional random combination, even on arbitrary tables. -/
theorem contraction_extra (op : Arithmetic E) (p k : Nat) (s : Table E) :
    {d : Table E | observe op compiledForms p k s d ≠ observe op original p k s d} = ∅ := by
  simp [observation_eq]

end MldsaGkr.Security128.Contract
