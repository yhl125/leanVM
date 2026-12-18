import MldsaGkr.Bridge.MatrixRows.Prefix
import MldsaGkr.Bridge.HintProduct

namespace MldsaGkr.Bridge.MatrixRows
open MldsaGkr.Rows MldsaGkr.Lattice MLDSA.Spec MLDSA.Lemmas.ZEncoding Records RejectionPrefix

/-- Section 8, type 1. The ninth ordinal bit in the tuple is zero. -/
def packed (pos : Nat) (r j : Fin 4) (rank value : Nat) :=
  value + 2^23*rank + 2^32*stream r j + 2^36 + 2^40*(pos%2^24)

private theorem project {p₁ p₂ o₁ o₂ v₁ v₂ : Nat} {r₁ j₁ r₂ j₂ : Fin 4}
    (hp₁ : p₁ < 2^24) (hp₂ : p₂ < 2^24) (ho₁ : o₁ < 256) (ho₂ : o₂ < 256)
    (hv₁ : v₁ < 2^23) (hv₂ : v₂ < 2^23)
    (h : packed p₁ r₁ j₁ o₁ v₁ = packed p₂ r₂ j₂ o₂ v₂) :
    p₁ = p₂ ∧ r₁ = r₂ ∧ j₁ = j₂ ∧ o₁ = o₂ ∧ v₁ = v₂ := by
  simp only [packed, stream, Nat.mod_eq_of_lt hp₁, Nat.mod_eq_of_lt hp₂] at h
  have l₁ := r₁.isLt
  have l₂ := r₂.isLt
  have l₃ := j₁.isLt
  have l₄ := j₂.isLt
  exact ⟨by lia, Fin.ext (by lia), Fin.ext (by lia), by lia, by lia⟩

def batchWords {P : Nat} (leaves : Fin P → Fin 4 → Fin 4 → List Nat) : Multiset Nat :=
  ↑((List.finRange P).flatMap fun p =>
    (List.finRange 4).flatMap fun r => (List.finRange 4).flatMap fun j => leaves p r j)

def xaLeaves {P : Nat} (g : Stack P) (p : Fin P) (r j : Fin 4) :=
  (List.range 512).filterMap fun u =>
    let c := xaCol g p r j u
    if u < 336 ∧ c 55 then some (packed p r j (ord c % 256) (val c)) else none

def ahLeaves {P : Nat} (g : Stack P) (p : Fin P) (r j : Fin 4) :=
  (List.finRange 256).map fun f => packed p r j f.val (ahValue g p (matrixAddr r j f))

def ExactProduct {P : Nat} (g : Stack P) := batchWords (xaLeaves g) = batchWords (ahLeaves g)

private theorem mem_batch {P : Nat} {leaves : Fin P → Fin 4 → Fin 4 → List Nat} {w : Nat} :
    w ∈ batchWords leaves ↔ ∃ p r j, w ∈ leaves p r j := by
  change w ∈ List.flatMap _ _ ↔ _
  simp [List.mem_flatMap, List.mem_finRange]

variable {P : Nat} {g : Stack P} {p : Fin P} {ρ : Bytes} {r j : Fin 4}

private theorem source_row (cap : P ≤ 2^24) (product : ExactProduct g) (f : Fin 256) :
    ∃ u < 336, let c := xaCol g p r j u
      (out c "em")[0]! = true ∧ ord c % 256 = f.val ∧ val c = ahValue g p (matrixAddr r j f) := by
  let a := ahValue g p (matrixAddr r j f)
  have member : packed p r j f.val a ∈ batchWords (ahLeaves g) :=
    mem_batch.mpr ⟨p,r,j, List.mem_map.mpr ⟨f, List.mem_finRange f, rfl⟩⟩
  rw [← product] at member
  obtain ⟨p',r',j',h⟩ := mem_batch.mp member
  obtain ⟨u, _, emitted⟩ := List.mem_filterMap.mp h
  dsimp only at emitted
  split at emitted
  next yes =>
    have eq := Option.some.inj emitted
    obtain ⟨pos, rfl, rfl, rank, v⟩ := project (by have := p'.isLt; lia)
      (by have := p.isLt; lia) (Nat.mod_lt _ (by decide)) f.isLt (bitValue_lt _ _)
      (bitValue_lt _ _) eq
    cases Fin.ext pos
    exact ⟨u, yes.1, by rw [em_column]; exact yes.2, rank, v⟩
  next => cases emitted

private theorem ranked (cap : P ≤ 2^24) (rows : RowWiring g p r j)
    (bytes : XSBytes g p ρ r j) (product : ExactProduct g) (f : Fin 256) :
    ∃ pre post : List Zq, pre.length = f.val ∧
      acceptedPrefix (matrixStream ρ r j) 336 =
        pre ++ (ahValue g p (matrixAddr r j f) : Zq) :: post ∧
      ahValue g p (matrixAddr r j f) < q := by
  obtain ⟨u, hu, em, rank, v⟩ := source_row cap product f
  rw [(xa_ports _ (rows.accept u (by lia))).1] at em
  have yes : val (xaCol g p r j u) < q ∧ ord (xaCol g p r j u) < 256 := by simpa using em
  rw [Nat.mod_eq_of_lt yes.2, before rows bytes u (by lia)] at rank
  have cand := (row_candidate rows bytes u hu).symm.trans v
  have small := v ▸ yes.1
  let s := matrixStream ρ r j
  have hd : decode (tripleAt s u) = some (ahValue g p (matrixAddr r j f) : Zq) := by
    change (if candidate (tripleAt s u) < q then some (candidate (tripleAt s u) : Zq) else none) = _
    rw [cand, ite_eq_left small]
  obtain ⟨tail, eq⟩ := prefix_tail s (u+1) 336 (by lia)
  exact ⟨acceptedPrefix s u, tail, rank, by simpa [prefix_step s u, hd] using eq, small⟩

theorem matrix_prefix_sufficient (cap : P ≤ 2^24) (rows : RowWiring g p r j)
    (bytes : XSBytes g p ρ r j) (product : ExactProduct g) :
    n ≤ (acceptedPrefix (matrixStream ρ r j) 336).length := by
  obtain ⟨pre, post, len, eq, _⟩ := ranked cap rows bytes product 255
  rw [eq, List.length_append, List.length_cons, len]
  change 256 ≤ 255 + (post.length + 1)
  lia

theorem matrix_entry {t1 : IntPolyVec k} (key : pkDecode (readField g p .pk) = some (ρ,t1))
    (cap : P ≤ 2^24) (rows : RowWiring g p r j) (bytes : XSBytes g p ρ r j)
    (product : ExactProduct g) (f : Fin 256) :
    ahValue g p (matrixAddr r j f) = ((samples ρ r j).get f).val := by
  obtain ⟨_, dec, _⟩ := MldsaGkr.Bridge.pkDecode_shape _ (raw_lengths g p).1
  have rho := congrArg Prod.fst (Option.some.inj (key.symm.trans dec))
  have size : ρ.size = 32 := by
    rw [show ρ = _ from rho, ByteArray.size_extract, (raw_lengths g p).1]; decide
  have enough := matrix_prefix_sufficient cap rows bytes product
  rw [samples, rejNTTPoly_prefix ρ size r j enough f]
  obtain ⟨pre, post, len, eq, small⟩ := ranked cap rows bytes product f
  have hget := congrArg (fun l : List Zq => l[f.val]!) eq
  rw [getElem!_pos (acceptedPrefix (matrixStream ρ r j) 336) f.val (Nat.lt_of_lt_of_le f.isLt enough)] at hget
  rw [hget, ← len]
  simp [getElem!_pos, List.getElem_append_right, ZMod.val_natCast, Nat.mod_eq_of_lt small]

/-- Specialize AcceptedOutput in StageZero.rd_input to the 23 committed AcceptedOutput planes. -/
theorem ah_operand {t1 : IntPolyVec k} (key : pkDecode (readField g p .pk) = some (ρ,t1))
    (cap : P ≤ 2^24) (rows : ∀ r j, RowWiring g p r j)
    (bytes : ∀ r j, XSBytes g p ρ r j) (product : ExactProduct g) :
    ∀ r j f, ((ahValue g p (matrixAddr r j f) : ℤ) : Zq) = (samples ρ r j).get f := by
  intro r j f
  rw [matrix_entry key cap (rows r j) (bytes r j) product, Int.cast_natCast, ZMod.natCast_zmod_val]

end MldsaGkr.Bridge.MatrixRows
