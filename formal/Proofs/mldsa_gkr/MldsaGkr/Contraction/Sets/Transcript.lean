import MldsaGkr.Contraction.Sets.Generator
import MldsaGkr.Contraction.Sets.Product
import MldsaGkr.Security128.Contraction

/-! Offsets address the expanded scalar stream and the cached draws, in cells.
The Keccak walk leaves four pending slices. WHIR starts after the mixing draw. -/
namespace MldsaGkr.Contraction.Sets

def frontRuns (l : Lane) (p : Nat) : List Run :=
  let pairs := ((rhos l).map fun ρ => tri (p+ρ)).sum
  challenges 6 (p+l.base) 0 ++ [⟨1,0,1⟩, ⟨8,0,1⟩, ⟨2,0,pairs-1⟩,
    ⟨0,0,p+l.rowLog+1⟩, ⟨4,0,p+l.rowLog⟩] ++ challenges l.openings (p+l.slotBits) 0

def keccakWords (l : Lane) (p : Nat) :=
  let m := p+l.slotBits
  26 + 12*(47+2*(m-3)+33+3) + 2*(m+6) + 64

def layerRuns (l : Lane) (q : Nat) (m : MapId) : List Run :=
  let terminal := if m.depth = (layers l m.pw).length then 1 else 0
  [⟨terminal+47,0,1⟩, ⟨2,0,q⟩, ⟨3,0,Nat.clog 2 (gates l m).length⟩, ⟨3,0,1⟩] ++
    (if m.selector then [⟨2,0,10⟩] else [])

def familyRuns (l : Lane) (p : Nat) (f : Bool × Nat) (i : Nat) :=
  let k := p+f.2
  challenges (if i = 0 then 4 else 8) (k+(if f.1 then 6 else 7)) 0 ++
    (familyMaps l f.1).reverse.flatMap (layerRuns l (k-4))

def backRuns (l : Lane) (p : Nat) : List Run :=
  ((families l).zipIdx.flatMap fun (f,i) => familyRuns l p f i) ++
    [⟨0,0,p+21⟩, ⟨2,0,p+l.base+6⟩, ⟨64,0,1⟩, ⟨0,0,32⟩]

theorem no_work (l : Lane) (p : Nat) :
    ∀ r ∈ frontRuns l p ++ backRuns l p, r.grind = 0 := by
  intro r hr
  delta frontRuns backRuns at hr
  delta challenges at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((h|h)|h)|h
  · rcases h with rfl|rfl <;> rfl
  · rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  · rcases h with rfl|rfl <;> rfl
  · rcases h with ⟨⟨f,i⟩,_,hf⟩|rfl|rfl|rfl|rfl
    · delta familyRuns at hf
      delta challenges at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hf
      rcases hf with (rfl|rfl)|⟨m,_,hm⟩
      · rfl
      · rfl
      · unfold layerRuns at hm
        rcases List.mem_append.mp hm with h|h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl|rfl|rfl <;> rfl
        · split at h
          · rw [List.mem_singleton] at h
            exact h.symm ▸ rfl
          · contradiction
    all_goals rfl

def transcript (l : Lane) (expand : Expand) (p : Nat) : Replay × Replay :=
  let pre := replay expand ⟨0,0⟩ (frontRuns l p)
  (pre, replay expand (pre.1.advance (keccakWords l p - 4) 0) (backRuns l p))

theorem transcript_addresses (l : Lane) (p : Nat) :
    transcript l unrolled p = transcript l sequential p := by
  rw [show unrolled = sequential from
    funext fun w => funext fun g => funext fun c => funext (run_addresses w g c)]

theorem replay_order {σ : Type} (step : σ → Draw → σ)
    (keccak whir : Cursor → σ → σ) (seed : σ) (l : Lane) (p : Nat) :
    let run := fun e =>
      let (a,b) := transcript l e p
      whir b.1 (b.2.foldl step (keccak a.1 (a.2.foldl step seed)))
    run unrolled = run sequential := by
  dsimp only
  rw [transcript_addresses]

def call (l : Lane) (fixed : FixedFn) (select : Cursor → Cursor)
    (q : Nat) (m : MapId) (c : Cursor) : Call :=
  let here := fixed q (Nat.clog 2 (gates l m).length) c
  let next := if m.selector then select here.next else here.next
  ⟨m,here,next,(fixed q (Nat.clog 2 (rightWidth l m)) next).localPt.d⟩

def genCall (l : Lane) := call l Security128.Contract.fixedGen (·.advance 20 10)
def refCall (l : Lane) := call l Security128.Contract.fixedRef selectorRef

theorem call_eq (l : Lane) : genCall l = refCall l := by
  have f : Security128.Contract.fixedGen = Security128.Contract.fixedRef :=
    funext fun q => funext fun b => funext (Security128.Contract.fixed_addresses q b)
  have s : (fun c : Cursor => c.advance 20 10) = selectorRef := funext selector_addresses
  rw [genCall, refCall, f, s]

def familyPlan (l : Lane) (make : MakeCall) (p : Nat) (start : Cursor) (f : Bool × Nat) :=
  let k := p+f.2
  let first := start.advance 1 (k+(if f.1 then 6 else 7))
  let (last,cs) := (familyMaps l f.1).reverse.foldl (fun (c,cs) m =>
    let x := make (k-4) m c
    (x.afterSlot,cs ++ [x])) (first, ([] : List Call))
  (last.advance (if f.1 then 0 else 8) 0,cs)

def plan (l : Lane) (make : MakeCall) (p : Nat) (start : Cursor) :=
  (families l).foldl (fun (c,cs) f =>
    let (stop,more) := familyPlan l make p c f
    (stop,cs ++ more)) (start, ([] : List Call))

theorem plan_addresses (l : Lane) (p : Nat) (start : Cursor) :
    plan l (genCall l) p start = plan l (refCall l) p start := by rw [call_eq]

variable {F : Type}

def args (l : Lane) (x : Call) (d : Nat → F) : Args F :=
  ⟨(window x.here.localPt.d (Nat.clog 2 (gates l x.id).length)).map d, d x.here.operands.d,
    (window x.right (Nat.clog 2 (rightWidth l x.id))).map d,
    if x.id.selector then (window x.here.next.d 10).map d else []⟩

theorem every_map [Field F] (l : Lane) (p : Nat) (_hp : profile l p)
    (m : MapId) (_hm : m ∈ publicMaps l) (extra : Nat) (c : Cursor) (d : Nat → F) :
    let q := p+extra-4
    generated l m (args l (genCall l q m c) d) =
      reference l m (args l (refCall l q m c) d) := by
  rw [call_eq]
  exact generator_correct ..

theorem all_calls [Field F] (l : Lane) (p : Nat) (start : Cursor) (d : Nat → F) :
    ((plan l (genCall l) p start).2.map fun x => generated l x.id (args l x d)) =
    ((plan l (refCall l) p start).2.map fun x => reference l x.id (args l x d)) := by
  rw [plan_addresses]
  exact List.map_congr_left fun x _ => generator_correct ..

end MldsaGkr.Contraction.Sets
