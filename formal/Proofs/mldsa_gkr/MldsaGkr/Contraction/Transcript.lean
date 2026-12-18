import MldsaGkr.Contraction.Product
import MldsaGkr.Contraction.Generator

/-! Offsets count E cells, before encoding them as powers of GEN. Draw indices address the
cached draw array. The custom Keccak replay and the WHIR suffix have their own squeezes. -/
namespace MldsaGkr.Contraction

structure Run where
  words : Nat
  grind : Nat
  count : Nat
  deriving Repr, DecidableEq

def stride (words grind : Nat) := words + if grind = 0 then 0 else 1

structure Draw where
  start : Cursor
  words : Nat
  grind : Nat
  deriving Repr, DecidableEq

/-- Pending scalars in overwrite order, then a tagged nonce only for positive work. -/
def Draw.reads (x : Draw) :=
  (window x.start.s x.words, if x.grind = 0 then none else some (x.start.s+x.words),
   x.grind, x.start.d)

abbrev Replay := Cursor × List Draw

def sequential (w g : Nat) (c : Cursor) : Nat → Replay
  | 0 => (c, [])
  | n+1 =>
    let (atDraw, xs) := sequential w g c n
    (atDraw.advance (stride w g) 1, xs ++ [⟨atDraw,w,g⟩])

def unrolled (w g : Nat) (c : Cursor) (n : Nat) : Replay :=
  let pos := fun i => c.advance (i * stride w g) i
  (pos n, (List.range n).map fun i => ⟨pos i,w,g⟩)

theorem run_addresses (w g : Nat) (c : Cursor) (n : Nat) :
    unrolled w g c n = sequential w g c n := by
  induction n with
  | zero => simp [unrolled, sequential, Cursor.advance]
  | succ n ih =>
    rw [sequential, ← ih, unrolled, unrolled, List.range_succ]
    simp [Cursor.advance, Nat.succ_mul, Nat.add_assoc]

abbrev Expand := Nat → Nat → Cursor → Nat → Replay

def replay (expand : Expand) (c : Cursor) (runs : List Run) : Replay :=
  runs.foldl (fun (cur,xs) r =>
    let (next,ys) := expand r.words r.grind cur r.count
    (next,xs ++ ys)) (c,[])

def grindBits (n : Nat) := Nat.clog 2 n - 3

def challenges (pending count grind : Nat) : List Run :=
  [⟨pending,grind,1⟩, ⟨0,0,count-1⟩]

def frontRuns (p : Nat) : List Run :=
  let pairs := (Verifier.Data.productRhos.map fun ρ => tri (p+ρ)).sum
  challenges 6 (p+16) 15 ++ [⟨1,grindBits (5720*2^p),1⟩,
    ⟨8,0,1⟩, ⟨2,0,pairs-1⟩] ++ challenges 0 (p+15) (grindBits (p+470)) ++
    [⟨4,0,p+14⟩] ++ challenges 615 (p+7) (grindBits (p+7))

def families : List (Bool × Nat) := [(false,13),(false,12),(false,10),(true,10)]

def layerRuns (q : Nat) (m : MapId) : List Run :=
  let terminal := if m.depth = (if m.pw then 13 else 9) then 1 else 0
  [⟨terminal+47,3,1⟩, ⟨2,0,q⟩, ⟨3,0,Nat.clog 2 m.gates.length⟩, ⟨3,0,1⟩] ++
    (if m.selector then [⟨2,0,10⟩] else [])

def familyRuns (p : Nat) (f : Bool × Nat) : List Run :=
  let bits := p+f.2+(if f.1 then 6 else 7)
  let pending := if f.2 = 13 then 0 else 8
  challenges pending bits (grindBits bits) ++
    (familyMaps f.1).reverse.flatMap (layerRuns (p+f.2-4))

def backRuns (p : Nat) : List Run :=
  families.flatMap (familyRuns p) ++ challenges 0 (p+21) (grindBits (p+704)) ++
    [⟨2,0,p+22⟩] ++ challenges 64 16 13 ++ challenges 0 16 13 ++ [⟨0,0,1⟩]

def transcript (expand : Expand) (p keccakWords : Nat) : Replay × Replay :=
  let pre := replay expand ⟨0,0⟩ (frontRuns p)
  (pre, replay expand (pre.1.advance keccakWords 0) (backRuns p))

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

structure Fixed where
  start : Cursor
  pack : Cursor
  localPt : Cursor
  operands : Cursor
  next : Cursor
  deriving Repr, DecidableEq

def fixedRef (q b : Nat) (c : Cursor) : Fixed :=
  let pack := ((c.advance 47 0).advance 1 1)
  let loc := pack.advance (2*q) q
  let triple := loc.advance (3*b) b
  ⟨c,pack,loc,triple,triple.advance 3 1⟩

def fixedGen (q b : Nat) (c : Cursor) : Fixed :=
  ⟨c, ⟨c.s+48,c.d+1⟩, ⟨c.s+48+2*q,c.d+1+q⟩,
    ⟨c.s+48+2*q+3*b,c.d+1+q+b⟩, ⟨c.s+51+2*q+3*b,c.d+2+q+b⟩⟩

theorem fixed_addresses (q b : Nat) (c : Cursor) : fixedGen q b c = fixedRef q b c := by
  simp only [fixedRef, fixedGen, Cursor.advance, Fixed.mk.injEq, Cursor.mk.injEq, true_and]
  omega

def selectorRef (c : Cursor) := (sequential 2 0 c 10).1

theorem selector_addresses (c : Cursor) : c.advance 20 10 = selectorRef c := by
  rw [selectorRef, ← run_addresses]
  rfl

abbrev FixedFn := Nat → Nat → Cursor → Fixed

structure Call where
  id : MapId
  here : Fixed
  afterSlot : Cursor
  right : Nat
  deriving Repr, DecidableEq

def call (fixed : FixedFn) (select : Cursor → Cursor) (q : Nat) (m : MapId) (c : Cursor) : Call :=
  let here := fixed q (Nat.clog 2 m.gates.length) c
  let next := if m.selector then select here.next else here.next
  ⟨m,here,next,(fixed q (Nat.clog 2 m.rightWidth) next).localPt.d⟩

def genCall := call fixedGen (·.advance 20 10)
def refCall := call fixedRef selectorRef

theorem call_eq : genCall = refCall := by
  have f : fixedGen = fixedRef :=
    funext fun q => funext fun b => funext (fixed_addresses q b)
  have s : (fun c : Cursor => c.advance 20 10) = selectorRef := funext selector_addresses
  rw [genCall, refCall, f, s]

abbrev MakeCall := Nat → MapId → Cursor → Call

def familyPlan (make : MakeCall) (p : Nat) (start : Cursor) (f : Bool × Nat) :=
  let k := p+f.2
  let bits := k+(if f.1 then 6 else 7)
  let first := start.advance 2 bits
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

variable {E : Type}

def Call.args (x : Call) (d : Nat → E) : Args E :=
  ⟨(window x.here.localPt.d (Nat.clog 2 x.id.gates.length)).map d, d x.here.operands.d,
    (window x.right (Nat.clog 2 x.id.rightWidth)).map d,
    if x.id.selector then (window x.here.next.d 10).map d else []⟩

def profile (p : Nat) : Prop := 4 ≤ p ∧ p ≤ 24

theorem every_map [Field E] (p : Nat) (_hp : profile p) (m : MapId) (_hm : m ∈ publicMaps)
    (extra : Nat) (c : Cursor) (d : Nat → E) :
    let q := p+extra-4
    generated m ((genCall q m c).args d) = reference m ((refCall q m c).args d) := by
  rw [call_eq]
  exact generator_correct ..

theorem all_calls [Field E] (p : Nat) (start : Cursor) (d : Nat → E) :
    ((plan genCall p start).2.map fun x => generated x.id (x.args d)) =
    ((plan refCall p start).2.map fun x => reference x.id (x.args d)) := by
  rw [plan_addresses]
  exact List.map_congr_left fun x _ => generator_correct ..

end MldsaGkr.Contraction
