import MldsaGkr.Reduction.LinearConsistency.Native
import Statement.Field

namespace MldsaGkr.Reduction.LinearConsistency
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.MatrixRows MldsaGkr.Rows
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction.FixedProjection (bitE bitE_xor)
open MldsaGkr.Reduction.TerminalDraw (Bits address weight)
open MldsaGkr.Reduction.Sumcheck
open MvPolynomial
noncomputable section
open scoped Classical

def stride : Family → ℕ
  | .responseBits | .matrixCandidate => 32 | .matrixCounter => 16 | .challengeRecurrence => 2 | .signBit | .messagePrefix => 1
  | _ => 8

/-- The loop guards, expressed in the native loop variables. MatrixCandidate has sixteen
streams and HintIndex runs the same eighty-row loop once for each of two banks. -/
def emitted : Family → ℕ → ℕ → Prop
  | .responseBits,r,b => r < 1024 ∧ b < 18
  | .highBits,r,b => r < 1024 ∧ b < 6
  | .matrixCandidate,r,b => r/512 < 16 ∧ r%512 < 336 ∧ b < 23
  | .matrixCounter,r,b => r < 8192 ∧ b < 9
  | .challengeByte,r,b => r < 264 ∧ b < 8
  | .challengeCounter,r,b => r < 512 ∧ b < 6
  | .signBit,r,b => r < 39 ∧ b = 0
  | .challengeRecurrence,r,b => r < 40*256 ∧ b < 2
  | .hintIndex,r,b => (r < 80 ∨ (128 ≤ r ∧ r-128 < 80)) ∧ b < 8
  | .hintEndpoint,r,b => r < 4 ∧ b < 8
  | .messagePrefix,r,b => r < 320 ∧ b = 0

theorem emitted_iff (f : Family) (r b : ℕ) : emitted f r b ↔ f.active r b := by
  cases f <;> simp only [emitted, Family.active] <;> lia

def location (f : Family) (r b : ℕ) := b + stride f * r

private theorem geometry (f : Family) {r b : ℕ} (h : f.active r b) :
    location f r b < 2^localDim f ∧
    location f r b / stride f = r ∧ location f r b % stride f = b := by
  cases f <;> simp only [Family.active] at h <;>
    norm_num [location, stride, localDim, dims, pinSlot, List.getElem_cons_succ] <;> lia

/-- Native sparse rows at integer table indices. Unvisited indices have no taps.
The two endpoints are the layout's local stack offsets and named committed ports. -/
def taps (f : Family) (j : ℕ) : Option (WireSource × WireSource) :=
  let r := j / stride f
  let b := j % stride f
  if emitted f r b then some (nativePair f r b) else none

def entryWeight {E : Type*} [Field E] {p : ℕ} (f : Family)
    (j : Fin (2^localDim f)) (i : Fin (2^p)) (τ : Fin (localDim f) → E) (pos : Fin p → E) :=
  weight τ ((address _).symm j) * weight pos ((address _).symm i)

/-- The coefficient is a nonzero polynomial function: at this entry's Boolean
location and position it is one. It can vanish at other verifier draws. -/
theorem pins_covered {E : Type*} [Field E] {p : ℕ} (f : Family) (i : Fin (2^p))
    (r b : ℕ) (h : f.active r b) :
    ∃ j : Fin (2^localDim f), j.val = location f r b ∧ taps f j = some (f.pins r b) ∧
      (∀ r' b', f.active r' b' → location f r' b' = j.val → r' = r ∧ b' = b) ∧
      (∃ τ pos, entryWeight (E := E) f j i τ pos = 1) := by
  obtain ⟨lt,hr,hb⟩ := geometry f h
  let j : Fin (2^localDim f) := ⟨_,lt⟩
  refine ⟨j,rfl,?_,?_,?_,?_,?_⟩
  · simp [j, taps, nativePair_eq, hr, hb, (emitted_iff ..).mpr h]
  · intro r' b' h' eq
    obtain ⟨_,hr',hb'⟩ := geometry f h'
    change location f r' b' = location f r b at eq
    rw [eq, hr] at hr'
    rw [eq, hb] at hb'
    exact ⟨hr'.symm,hb'.symm⟩
  · exact vertex ((address _).symm j)
  · exact vertex ((address _).symm i)
  · simp [entryWeight, weight_vertex]

variable {E : Type*} [Field E] {P : ℕ}

/-- Evaluate the port's compiled affine form, including its constant, in E.
The native bit and zero taps need no template expansion. -/
def linearRead (g : Stack P) (i : Fin P) : WireSource → E
  | .zero => 0
  | .bit a => bitE (plane g i a)
  | .portBit t r k b =>
    (RowConstraints.portAt t k b).form.value (fun x =>
      bitE (Sum.elim (column g i t r) (publicBit t r) x))

/-- Only these derived ports occur in the sparse relations. All others used by
families are primary projections, already represented by their bit offsets. -/
inductive Derived where | digit | xaNext | scNext | sbNext

def Derived.table : Derived → Table
  | .digit => .rd | .xaNext => .xa | .scNext => .sc | .sbNext => .sb
def Derived.key : Derived → String | .digit => "digit" | _ => "nxt"
def Derived.width : Derived → ℕ | .xaNext => 9 | .sbNext => 2 | _ => 6

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000 in
private theorem derivedBits (k : Derived) (c u : ℕ → Bool) :
    (port k.key (RowConstraints.ports k.table)).map (RowConstraints.Wire.bit c u) =
    port k.key ((template k.table c u).read c k.table.primary).2 := by
  cases k <;> cbv

private theorem derivedCert (k : Derived) :
    (port k.key (RowConstraints.ports k.table)).length = k.width ∧
    (port k.key (RowConstraints.ports k.table)).all (fun w => w.inRange k.table &&
       decide (w.form.bound ≤ 1)) = true := by cases k <;> decide +kernel

private theorem derived_read [CharP E 2] (g : Stack P) (i : Fin P) (k : Derived)
    (r b : ℕ) (hb : b < k.width) :
    linearRead (E := E) g i (.portBit k.table r k.key b) =
    bitE ((WireSource.portBit k.table r k.key b).read g i) := by
  let ws := port k.key (RowConstraints.ports k.table)
  have lt : b < ws.length := (derivedCert k).1 ▸ hb
  have hm := List.getElem_mem (l := ws) lt
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (derivedCert k).2 _ hm)
  simp only [linearRead, RowConstraints.portAt, WireSource.read]
  rw [RowConstraints.Wire.value_bit, ← derivedBits]
  have get : ws.getD b RowConstraints.Wire.zero = ws[b] := List.getD_eq_getElem _ _ lt
  change bitE ((ws.getD b _).bit _ _) = bitE ((ws.map _)[b]!)
  rw [get, getElem!_pos _ _ (by simpa using lt), List.getElem_map]
  congr 1
  exact RowConstraints.Wire.read_columns _ _ ok.1 _ _ _ fun a ha =>
    (rowCol_eq g i _ _ _ ha).symm

def residual (g : Stack P) (i : Fin P) (f : Family) (j : ℕ) : E :=
  match taps f j with
  | some (a,b) => linearRead g i a + linearRead g i b
  | none => 0

private theorem pair_read [CharP E 2] (g : Stack P) (i : Fin P) (f : Family)
    (r b : ℕ) (h : f.active r b) :
    let ab := f.pins r b
    linearRead (E := E) g i ab.1 + linearRead g i ab.2 =
      bitE (ab.1.read g i ^^ ab.2.read g i) := by
  dsimp only
  rw [bitE_xor]
  cases f with
  | highBits => exact congrArg (_ + ·) (derived_read g i .digit r b h.2)
  | matrixCounter =>
    simp only [Family.pins]
    split
    · rfl
    · exact congrArg (_ + ·) (derived_read g i .xaNext (r-1) b h.2)
  | challengeCounter =>
    simp only [Family.pins]
    split
    · rfl
    · exact congrArg (_ + ·) (derived_read g i .scNext (r-1) b h.2)
  | challengeRecurrence =>
    simp only [Family.pins]
    split
    · rfl
    · exact congrArg (_ + ·) (derived_read g i .sbNext (r-256) b h.2)
  | hintIndex | messagePrefix =>
    simp only [Family.pins]
    split_ifs <;> rfl
  | _ => rfl

private theorem pair_zero [CharP E 2] (g : Stack P) (i : Fin P) (f : Family) (r b : ℕ)
    (h : f.active r b) : linearRead (E := E) g i (f.pins r b).1 + linearRead g i (f.pins r b).2 = 0
    ↔ (f.pins r b).1.read g i = (f.pins r b).2.read g i := by
  rw [pair_read g i f r b h]
  cases (f.pins r b).1.read g i <;> cases (f.pins r b).2.read g i <;> simp

theorem family_linear_iff [CharP E 2] {p : ℕ} (g : Stack (2^p)) (i : Fin (2^p)) (f : Family) :
    (∀ j : Fin (2^localDim f), residual (E := E) g i f j = 0) ↔ Equations g i f := by
  constructor
  · intro all r b h
    obtain ⟨j,_,row,_,_⟩ := pins_covered (E := E) f i r b h
    apply (pair_zero (E := E) g i f r b h).mp
    simpa only [residual, row] using all j
  · intro all j
    simp only [residual, taps, nativePair_eq]
    split_ifs with h
    · exact (pair_zero g i f _ _ ((emitted_iff ..).mp h)).mpr (all _ _ ((emitted_iff ..).mp h))
    · rfl

end
end MldsaGkr.Reduction.LinearConsistency
