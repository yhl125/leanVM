import MldsaGkr.Bridge.MatrixRows.Rows

namespace MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Rows Records MatrixRows

inductive Table where
  | rd | zd | xa | sc | sj | sb | hd | he | ah
  deriving DecidableEq, Repr

def Table.height : Table → Nat
  | .rd | .zd => 1024 | .xa => 8192 | .sc => 512 | .sj => 64
  | .sb => 16384 | .hd => 128 | .he => 1 | .ah => 4096

def Table.base : Table → Nat
  | .rd => 1447936 | .zd => 1641472 | .xa => 786432 | .sc => 1762304
  | .sj => 2752896 | .sb => 557056 | .hd => 2742528 | .he => 2753600 | .ah => 1327104

def Table.primary : Table → Nat
  | .rd | .hd => 48 | .zd => 18 | .xa | .he => 32 | .sc => 14
  | .sj => 11 | .sb => 13 | .ah => 23

def Table.gates : Table → Nat
  | .rd => 141 | .zd => 100 | .xa => 33 | .sc => 27 | .sj | .ah => 0
  | .sb => 11 | .hd => 65 | .he => 31

def columnOffset (t : Table) (r c : Nat) : Nat :=
  match t with
  | .sb => if c < 11 then Table.sj.base + 64*c + r/256
           else t.base + t.height*(c-11) + r
  | .hd => if c < 32 then Table.he.base + c else t.base + t.height*(c-32) + r
  | _ => t.base + t.height*c + r

def publicBit (t : Table) (r b : Nat) : Bool :=
  if b < 8 then (r%256).testBit b else
    match t with
    | .sb => decide (r/256 < 39 ∧ 217+r/256 = r%256)
    | .hd => decide (r ≠ 0)
    | _ => false

def template {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (t : Table) (c u : Nat → B) : Circuit B :=
  match t with
  | .rd => Rounding c | .zd => Response c | .xa => MatrixAccept c | .sc => SampleChallenge c
  | .sb => SparseBall c u | .hd => HintDecode c u | .he => HintEnds c
  | .sj => .ret ([], [("J", wires c 0 8), ("s", [c 8]), ("cj", wires c 9 2)])
  | .ah => .ret ([], [("v", wires c 0 23)])

/-- Inspect each allocated gate with its committed output. At the leaf lists the affine zeros followed by the Boolean product-zero residuals. -/
def Pointwise : Circuit Bool → List Bool → Prop
  | .gate l r k, b :: bs => (b ^^ (l && r)) = false ∧ Pointwise (k b) bs
  | .ret (zeros, _), [] => ∀ b ∈ zeros, b = false
  | _, _ => False

theorem accepts_of_pointwise (d : Circuit Bool) (aux : List Bool) (h : Pointwise d aux) :
    d.accepts aux (fun _ => True) := by
  have inspect : ∃ gs zs ps, d.inspect aux = some (gs, zs, ps) ∧
      (∀ v ∈ gs, v = false) ∧ (∀ v ∈ zs, v = false) := by
    induction d generalizing aux with
    | ret out =>
      obtain ⟨zs, ps⟩ := out
      cases aux with
      | nil => exact ⟨[], zs, ps, rfl, by simp, h⟩
      | cons => exact False.elim h
    | gate l r k ih =>
      cases aux with
      | nil => exact False.elim h
      | cons b bs =>
        obtain ⟨gs, zs, ps, hi, hg, hz⟩ := ih b bs h.2
        refine ⟨(b ^^ (l && r)) :: gs, zs, ps, ?_, ?_, hz⟩
        · simp [Program.inspect, hi]; rfl
        · exact List.forall_mem_cons.mpr ⟨h.1, hg⟩
  obtain ⟨gs, zs, ps, hi, hg, hz⟩ := inspect
  exact ⟨_, ps, by simp [Circuit.residuals, hi], List.forall_mem_append.mpr ⟨hg,hz⟩, trivial⟩

variable {P : Nat} (g : Stack P) (i : Fin P)

def column (t : Table) (r b : Nat) := plane g i (columnOffset t r b)

/-- Rounding uses 189-bit representation, packed from these same 189 planes. -/
def rowCol (t : Table) (r : Nat) : Nat → Bool :=
  match t with
  | .rd => (BitVec.ofNat 189 (MLDSA.Lemmas.ZEncoding.bitValue (column g i .rd r) 189)).getLsbD
  | _ => column g i t r

theorem rowCol_eq (t : Table) (r b : Nat) (hb : b < t.primary + t.gates) :
    rowCol g i t r b = column g i t r b := by
  cases t <;> try rfl
  simp only [rowCol, BitVec.getLsbD, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (MLDSA.Lemmas.ZEncoding.bitValue_lt _ _)]
  exact MLDSA.Lemmas.ZEncoding.bitValue_testBit _ _ _ hb

def RowAt (t : Table) (r : Nat) : Prop :=
  let c := rowCol g i t r
  Pointwise (template t c (publicBit t r)) (wires c t.primary t.gates)

/-- At a Boolean cube point the short-table pad product selects all high bits one. -/
def CubeRows (t : Table) : Prop := ∀ x < 16384,
  x / t.height = 16384 / t.height - 1 → RowAt g i t (x % t.height)

theorem row_of_cube (t : Table) (h : CubeRows g i t) (r : Nat) (hr : r < t.height) :
    RowAt g i t r := by
  have lift := h (16384 - t.height + r)
  cases t <;> simp only [Table.height] at * <;>
    exact (by convert lift (by lia) (by lia) using 2; lia)

end MldsaGkr.Bridge.ConstraintWiring
