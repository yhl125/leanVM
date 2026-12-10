module

public import Gadget.Arithmetic

@[expose] public section

namespace Gadget.Netlist

abbrev Form := List Nat
abbrev Bits := Nat → Bool
abbrev Public := Nat → List Nat

def parity (v : Bits) (xs : Form) : Bool := xs.foldr (fun i b => v i ^^ b) false

def selectedWord (cs : List Nat) (bs : List Bool) : Nat :=
  (cs.zipWith (fun c b => if b then c else 0) bs).foldr Nat.xor 0

theorem selectedWord_bit (cs : List Nat) (bs : List Bool) (k : Nat) :
    (selectedWord cs bs).testBit k =
      (cs.zipWith (fun c b => c.testBit k && b) bs).foldr Bool.xor false := by
  induction cs generalizing bs with
  | nil => simp [selectedWord]
  | cons c cs ih =>
    cases bs with
    | nil => simp [selectedWord]
    | cons b bs =>
      change ((if b then c else 0) ^^^ selectedWord cs bs).testBit k = _
      rw [Nat.testBit_xor, ih]
      cases b <;> simp

structure Gate where
  x : Form
  y : Form
  z : Form
  select : Option (Nat × Nat) := none
  deriving DecidableEq, Inhabited

def Gate.eval (g : Gate) (p : Public) (v : Bits) : Bool :=
  let z := match g.select with
    | none => parity v g.z
    | some (w, b) => (selectedWord (p w) (g.z.map v)).testBit b
  z ^^ (parity v g.x && parity v g.y)

def Gate.rename (g : Gate) (f : Nat → Nat) : Gate :=
  ⟨g.x.map f, g.y.map f, g.z.map f, g.select⟩

theorem parity_map (xs : Form) (f : Nat → Nat) (v : Bits) :
    parity v (xs.map f) = parity (v ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [parity, List.foldr_cons] using congrArg (fun b => v (f a) ^^ b) ih

theorem eval_rename (g : Gate) (p : Public) (f : Nat → Nat) (v : Bits) :
    (g.rename f).eval p v = g.eval p (v ∘ f) := by
  simp only [Gate.rename, Gate.eval, parity_map, List.map_map]

def Gate.earlier (g : Gate) (i : Nat) : Bool := (g.x ++ g.y ++ g.z).all (· < i)

theorem Gate.congr_bits {g : Gate} {u v : Bits} (p : Public)
    (h : ∀ j ∈ g.x ++ g.y ++ g.z, u j = v j) : g.eval p u = g.eval p v := by
  have par (xs : List Nat) (ht : ∀ i ∈ xs, u i = v i) : parity u xs = parity v xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [parity, List.foldr_cons]
      rw [ht a (by simp), show xs.foldr _ false = xs.foldr _ false from ih (fun i hi => ht i (by simp [hi]))]
  have hz : g.z.map u = g.z.map v := List.map_congr_left (fun i hi => h i (by simp [hi]))
  simp only [Gate.eval, par g.x (fun i hi => h i (by simp [hi])),
    par g.y (fun i hi => h i (by simp [hi])), par g.z (fun i hi => h i (by simp [hi])), hz]

/-- Absolute wire names are a certificate for the relays, independent of physical gate order. -/
structure Graph where
  inputs : Nat
  lookupGate : Nat → Option Gate

def Graph.gate (g : Graph) (i : Nat) : Gate := (g.lookupGate (i - g.inputs)).getD default

def Graph.value (g : Graph) (p : Public) (input : Bits) (i : Nat) : Bool :=
  if i < g.inputs then input i else
    (g.gate i).eval p (fun j => if _h : j < i then g.value p input j else false)
termination_by i

def Graph.defines (g : Graph) (i : Nat) (a : Gate) : Bool :=
  decide (g.inputs ≤ i) && decide (g.lookupGate (i-g.inputs) = some a) && a.earlier i

theorem Graph.value_gate {g : Graph} {i : Nat} {a : Gate} (h : g.defines i a = true)
    (p : Public) (u : Bits) : g.value p u i = a.eval p (g.value p u) := by
  simp only [Graph.defines, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, ha⟩, he⟩ := h
  rw [Graph.value, ite_eq_right (by lia), Graph.gate, ha]
  apply Gate.congr_bits
  intro j hj
  have hj' := List.all_eq_true.mp he j hj
  simp_all

/-- The chunk tree permits kernel reduction of a random gate without traversing the archive. -/
inductive CodeTree
  | leaf (codes : List Nat)
  | fork (leftSize : Nat) (left right : CodeTree)

def CodeTree.get : CodeTree → Nat → Option Nat
  | .leaf xs, i => xs[i]?
  | .fork n l r, i => if i < n then l.get i else r.get (i-n)

structure Ports where
  size : Nat
  name : Nat → Nat

structure Layer where
  gates : List Gate
  width : Nat
  portNames : CodeTree

def names (l : Layer) : Ports := ⟨l.width, fun i => (l.portNames.get i).getD 0⟩
def readBits (a : Array Bool) (i : Nat) : Bool := a[i]?.getD false

def runLayer (p : Public) (v : Bits) (l : Layer) : Array Bool :=
  (l.gates.map (fun a => a.eval p v)).toArray

def runLayers (p : Public) (v : Bits) : List Layer → Bits
  | [] => v
  | l :: ls => runLayers p (readBits (runLayer p v l)) ls

def eachFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: as => f i a && eachFrom f (i+1) as

theorem eachFrom_at {α : Type} {f : Nat → α → Bool} {s : Nat} {xs : List α}
    (h : eachFrom f s xs = true) {i : Nat} (hi : i < xs.length) : f (s+i) xs[i] = true := by
  induction xs generalizing s i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using ha
    | succ i => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ht (i := i) (by simpa using hi)

def gateMatches (g : Graph) (prev : Ports) (l : Layer) (i : Nat) (a : Gate) : Bool :=
  let k := (names l).name i
  let r := a.rename prev.name
  a.earlier prev.size && (g.defines k r || decide (r = ⟨[], [], [k], none⟩))

def layerChecks (g : Graph) (prev : Ports) (l : Layer) : Bool :=
  decide (l.width = l.gates.length) && eachFrom (gateMatches g prev l) 0 l.gates

def wiring (g : Graph) (prev : Ports) : List Layer → Bool
  | [] => true
  | l :: ls => layerChecks g prev l && wiring g (names l) ls

def lastNames (prev : Ports) : List Layer → Ports
  | [] => prev
  | l :: ls => lastNames (names l) ls

theorem run_agrees {g : Graph} {p : Public} {input : Bits} {prev : Ports} {v : Bits}
    {ls : List Layer} (hw : wiring g prev ls = true)
    (hv : ∀ i < prev.size, v i = g.value p input (prev.name i)) :
    ∀ i < (lastNames prev ls).size,
      runLayers p v ls i = g.value p input ((lastNames prev ls).name i) := by
  induction ls generalizing prev v with
  | nil => exact hv
  | cons l ls ih =>
    obtain ⟨hl, hls⟩ := Bool.and_eq_true_iff.mp hw
    apply ih hls
    intro i hi
    obtain ⟨hwid, hall⟩ := Bool.and_eq_true_iff.mp hl
    have hil : i < l.gates.length := (of_decide_eq_true hwid) ▸ hi
    let a := l.gates[i]
    let k := (names l).name i
    have hc : gateMatches g prev l i a = true := by simpa [a] using eachFrom_at hall hil
    obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp hc
    have eqn := a.congr_bits p (u := v) (v := g.value p input ∘ prev.name)
      (fun j hj => hv j (of_decide_eq_true (List.all_eq_true.mp hb j hj)))
    have ha : a.eval p v = g.value p input k := by
      rw [eqn, ← eval_rename]
      rcases Bool.or_eq_true_iff.mp hc with h | h
      · exact (Graph.value_gate h p input).symm
      · rw [of_decide_eq_true h]
        simp [Gate.eval, parity, k]
    simpa [readBits, runLayer, k, a, hil] using ha

structure Circuit where
  inputs : List (String × Nat)
  layers : List Layer
  terminals : List Nat
  zeroColumns : List (String × Nat)

def Circuit.eval (c : Circuit) (p : Public) (u : Bits) : List Bool :=
  c.terminals.map (runLayers p u c.layers)

def initialNames (n : Nat) : Ports := ⟨n, id⟩

def Circuit.check (c : Circuit) (g : Graph) (outputs : List Nat) : Bool :=
  let init := initialNames g.inputs
  let last := lastNames init c.layers
  wiring g init c.layers && c.terminals.all (· < last.size) &&
    decide (c.terminals.map last.name = outputs)

theorem Circuit.eval_eq {c : Circuit} {g : Graph} {out : List Nat}
    (h : c.check g out = true) (p : Public) (u : Bits) :
    c.eval p u = out.map (g.value p u) := by
  obtain ⟨⟨hw, hb⟩, ho⟩ := (by simpa only [Circuit.check, Bool.and_eq_true, decide_eq_true_eq] using h)
  rw [← ho, List.map_map]
  apply List.map_congr_left
  intro i hi
  apply run_agrees hw _ i (of_decide_eq_true (List.all_eq_true.mp hb i hi))
  intro j hj
  have hj' : j < g.inputs := by simpa [initialNames] using hj
  change u j = g.value p u j
  rw [Graph.value, ite_eq_left hj']

end Gadget.Netlist
