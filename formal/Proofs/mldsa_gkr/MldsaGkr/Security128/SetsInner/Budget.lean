import MldsaGkr.Security128.SetsInner.Inner
import MldsaGkr.Security128.Budget

namespace MldsaGkr.Security128.SetsInner

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK count_depth)
open MldsaGkr.Verifier (StartsGroup rawError)
open Soundness
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem front_price {d b m : ℕ} {key : String} (ok : DepthOK (variant p hp) d)
    (h : (key,b,m) ∈ (Profiles.data (variant p hp)).budget) {x}
    (hx : x ∈ Profiles.usesOf (Profiles.groups (variant p hp) d)) (name : x.1 = key) :
    rawError x.2.1 ≤ (2 : ℝ≥0∞)⁻¹^b := by
  delta rawError
  rw [Whir.Params.div_card]
  exact Whir.Params.natMul_inv_pow_le
    ((front_use p hp ok h).2.1 x (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr name⟩))

theorem classified {n} (tag : Verifier.Sets.validCount (variant p hp) n) {x h q}
    (reach : (SetsRom.program p hp n x).Reachable h) (boundary : Boundary h)
    (after : (SetsRom.program p hp n x).after h = some q) (start : StartsGroup q) :
    let v := variant p hp
    let s := Profiles.schedule v (depth n)
    ∃ r : Price, 0 < r.repetitions ∧ r.work = grindBits h ∧
      (SetsFull.cert p hp n x).ε h ≤ rawError r.numerator ∧
      ((SetsFull.cert p hp n x).D h → esc (SetsFull.cert p hp n x).D h q ≤ rawError r.numerator) ∧
      ((∃ g ∈ Profiles.groups v (depth n), g.row = triple r) ∨
        r ∈ Profiles.ringFor (17+depth n) s.ℓ₀ s.ℓ₀ ∨ r ∈ levelPrices s.levels) := by
  obtain ⟨r,mem,pos,work,cost,escape⟩ := per_prefix p hp tag reach boundary after start
  refine ⟨r,pos,work,cost,escape,?_⟩
  delta SetsRom.prices Profiles.ledger Profiles.pricesFor at mem
  simp only [List.mem_append] at mem
  rcases mem with (hf|hr)|hw
  · left
    apply List.mem_map.mp
    rw [(front128 p hp ((count_depth _ _).mp tag).2).2.1]
    exact List.mem_map_of_mem hf
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hw)

/-- The stock query cap ends at total log 30, hence at depth 13. -/
theorem level_use {d} (ok : DepthOK (variant p hp) d) {pre rest : List Level} {lv : Level}
    (atLevel : (Profiles.schedule (variant p hp) d).levels = pre ++ lv :: rest) :
    Profiles.LevelUse d pre rest lv :=
  Profiles.level_use _ ok.1 (depth_le ok) atLevel

theorem margin128 {n} (tag : Verifier.Sets.validCount (variant p hp) n)
    (x : Digest256) (h : List Ev) :
    let d := depth n
    Profiles.CheckedFor 17 d (Profiles.schedule (variant p hp) d) ∧
    ((Profiles.events (variant p hp) d).map Occurrence.numerator).sum = (record p hp d).2.1 ∧
    2⁻¹ ^ min (grindBits h) 64 * (SetsFull.cert p hp n x).ε h ≤
      min (2⁻¹^128) (price (subtotal p hp d)) := by
  have ok := ((count_depth _ _).mp tag).2
  have a := SetsFull.group_discount p hp tag x h
  exact ⟨(plain128 p hp ok).1,(by_occurrence p hp tag).1,
    le_min (a.trans (SetsRom.sharp_margin_every_n p hp tag)) (a.trans (paid p hp tag))⟩

def queryUnits (d i : ℕ) : ℕ :=
  let r := (levelPrices (Profiles.schedule (variant p hp) d).levels)[3*i+1]?.getD ⟨0,0,0⟩
  charge r.work r.numerator

theorem replacements :
    queryUnits p hp 4 0 = 13756098433873577733 ∧ queryUnits p hp 13 1 = 10504525224530822132 ∧
    2^63 < queryUnits p hp 4 0 ∧ 2^63 < queryUnits p hp 13 1 := by
  rcases hp with rfl | rfl <;> decide +kernel

end MldsaGkr.Security128.SetsInner
