import MldsaGkr.Contraction.Selector

/-! The very tables imported by Verifier.Gadget. Depth is one-based in the guest. -/
namespace MldsaGkr.Contraction
open MldsaGkr.Verifier

abbrev Gate := List Nat × List Nat × List Nat

structure MapId where
  pw : Bool
  depth : Nat
  deriving DecidableEq, Repr

def familyMaps (pw : Bool) : List MapId :=
  ((List.range' 1 (if pw then 13 else 9)).filter fun d => pw || d != 4).map (⟨pw, ·⟩)

def publicMaps := familyMaps false ++ familyMaps true

def MapId.layers (m : MapId) := if m.pw then Data.pointwise else Data.butterfly
def MapId.gates (m : MapId) := m.layers.getD (m.depth-1) []
def MapId.selector (m : MapId) := !m.pw && m.depth == 5
def MapId.width (m : MapId) :=
  if m.depth == 1 then (if m.pw then Data.pointwiseInputs else Data.butterflyInputs)
  else (m.layers.getD (m.depth-2) []).length

def MapId.rightWidth (m : MapId) :=
  if m.depth == 1 then 0 else if m.selector then 227 else m.width

theorem inventory : publicMaps.length = 21 ∧ publicMaps.Nodup ∧
    (MapId.mk false 1).width = 119 ∧ (MapId.mk true 1).width = 280 ∧
    (MapId.mk false 5).width = 234 ∧ (MapId.mk false 3).gates.length = 227 := by
  decide +kernel

def taps (gs : List (Gate × Nat)) (port : Gate → List Nat) :=
  gs.flatMap fun (g,i) => (port g).map (i, ·)

variable {E : Type}

structure Args (E : Type) where
  left : List E
  beta : E
  right : List E
  slot : List E

section
variable [Zero E] [One E] [Add E] [Mul E]

def ports (gs : List (Gate × Nat)) (β : E) : List (Block E) :=
  [(1, taps gs (·.1)), (β, taps gs (·.2.1)), (β*β, taps gs (·.2.2))]

def gateOrder (gs : List (Gate × Nat)) (a : Table E) (β : E) :=
  gs.flatMap fun (g,i) =>
    g.1.map (·, a i) ++ g.2.1.map (·, a i * β) ++ g.2.2.map (·, a i * β * β)

def materialize (w : Nat) (a : Table E) := ((List.range w).map a).toArray

def reference (m : MapId) (v : Args E) : List E :=
  let w := m.gates.length
  let a := materialize w (live w v.left)
  let weights := scatter m.width (gateOrder m.gates.zipIdx (read a) v.beta)
  if m.depth == 1 then (List.range m.width).map (read weights)
  else
    let next := if m.selector then scatter 227 (signals (read weights) (selectionRef v.slot))
                else weights
    [dot m.rightWidth (read next) (live m.rightWidth v.right)]

def generated (m : MapId) (v : Args E) : List E :=
  let a := splitLive m.gates.length v.left
  let blocks := ports m.gates.zipIdx v.beta
  let rows := collect (signals a blocks)
  if m.depth == 1 then (List.range m.width).map rows
  else if m.selector then
    [contracted (fun j => if j < m.width then rows j else 0)
      (splitLive 227 v.right) (selectionGen v.slot)]
  else [contracted a (splitLive m.width v.right) blocks]

end

variable [Field E]

theorem materialize_live (w : Nat) (xs : List E) :
    read (materialize w (live w xs)) = live w xs := by
  funext j
  by_cases h : j < w <;> simp [materialize, read, live, h]

theorem gate_order (gs : List (Gate × Nat)) (a : Table E) (β : E) (j : Nat) :
    collect (gateOrder gs a β) j = collect (signals a (ports gs β)) j := by
  induction gs with
  | nil => simp [gateOrder, collect, signals, ports, taps]
  | cons t gs ih =>
    obtain ⟨⟨z,x,y⟩,i⟩ := t
    simp only [gateOrder, collect, signals, ports, taps, List.flatMap_cons, List.flatMap_nil,
      List.map_append, List.append_nil, List.sum_append, List.map_map, Function.comp_def,
      one_mul, mul_comm β (a i), mul_assoc] at *
    rw [ih]
    ac_rfl

theorem boundary_vector (w : Nat) (gs : List (Gate × Nat)) (a : Table E) (β : E) :
    (List.range w).map (collect (signals a (ports gs β))) =
    (List.range w).map (read (scatter w (gateOrder gs a β))) := by
  apply List.map_congr_left
  intro j hj
  rw [scatter_read, ite_eq_left (List.mem_range.mp hj), gate_order]

/-- Pointwise equality, including the full stored vector at depth one. -/
theorem generator_correct (m : MapId) (v : Args E) : generated m v = reference m v := by
  unfold generated reference
  simp only [live_prefix, materialize_live]
  split
  · exact boundary_vector ..
  · rename_i h
    have eq (w : Nat) (gs : List (Gate × Nat)) (a : Table E) (β : E) :
        read (scatter w (gateOrder gs a β)) = read (scatter w (signals a (ports gs β))) := by
      funext j
      rw [scatter_read, scatter_read, gate_order]
    simp only [MapId.rightWidth, h, Bool.false_eq_true, ite_false]
    split
    · have rows (w : Nat) (vs : List (Nat × E)) :
          (fun j => if j < w then collect vs j else 0) = read (scatter w vs) :=
        funext fun j => (scatter_read w vs j).symm
      rw [rows, eq, mask_identity, transpose_dot]
      intro j hj
      simp [live, Nat.not_lt.mpr hj]
    · rw [eq, transpose_dot]
      intro j hj
      simp [live, Nat.not_lt.mpr hj]

end MldsaGkr.Contraction
