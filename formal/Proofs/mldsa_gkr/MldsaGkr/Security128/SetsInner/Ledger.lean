import MldsaGkr.Security128.SetsInner.Front
import MldsaGkr.Security128.Sets.Outer.Prices
import MldsaGkr.Extraction.SetsFull.Scheduled.Bound

namespace MldsaGkr.Security128.SetsInner

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK count_depth)
open Soundness
open Extraction.SetsBase.Scheduled (rootCount)

variable (p : Params) (hp : Wide p)

abbrev subtotal (d : ℕ) := Profiles.roundedSum (SetsRom.prices p hp d)
abbrev coefficient := Profiles.coefficient (variant p hp)
abbrev record (d : ℕ) := (Profiles.row (variant p hp) d).record
abbrev worst := (Profiles.data (variant p hp)).worst

/-- Least integer charge, before multiplying by the number of repetitions. -/
theorem charge_le_iff (g a k : ℕ) : charge g a ≤ k ↔ a ≤ k * 2^min g 64 := by
  delta charge
  have pos := Nat.two_pow_pos (min g 64)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  omega

theorem audited {d} (ok : DepthOK (variant p hp) d) :
    let v := variant p hp
    Profiles.AccountFacts v d ∧ Profiles.QueryFacts v d ∧
    Profiles.LevelFacts v d ∧ Profiles.StockFacts v d :=
  ⟨Profiles.accounts _ ok.1 (depth_le ok), Profiles.query_bounds _ ok.1 (depth_le ok),
   Profiles.levels_ok _ ok.1 (depth_le ok), Profiles.stock _ ok.1 (depth_le ok)⟩

theorem plain128 {d} (ok : DepthOK (variant p hp) d) :
    let s := Profiles.schedule (variant p hp) d
    Profiles.CheckedFor 17 d s ∧
    LeanVM.Parameters.Whir.ladder (17+d) 1 = (if d ≤ 13 then some (config s) else none) ∧
    pairs s.ℓ₀ * (17+d) ≤ 2^29 ∧ 6*s.ℓ₀ ≤ 2^15 ∧ rootCount p hp d ≤ 9 ∧
    levelsOK (d+1) true s.levels = true ∧ WhirExt.roundListSumS s ≤ 62998 := by
  obtain ⟨_,_,⟨_,levels,_,lead,ring,_,_,lift⟩,stock⟩ := audited p hp ok
  refine ⟨(Profiles.checked _ ok.1 (depth_le ok)).1,stock.1,lead,ring,?_,levels,lift⟩
  change (config (Profiles.schedule (variant p hp) d)).length ≤ 9
  rw [WhirExt.Sets.levels_count p hp ok]
  have := depth_le ok
  omega

/-- The stored verifier ceiling is attained by the larger of the two call expressions. -/
theorem accounts {d} (ok : DepthOK (variant p hp) d) :
    let v := (record p hp d).1
    let q := SetsRom.QV p hp d
    q = v ∧ max LeanVM.verifierQueries (max v 512) + 1 ≤ allowance d ∧
    q + 90 ≤ allowance d ∧ allowance d ≤ 2^26 ∧
    q * rootCount p hp d ≤ 2^64 ∧ q * 4 ≤ LeanVM.verifierPermCalls ∧
    SetsRom.S p hp d = (record p hp d).2.1 ∧
    subtotal p hp d = (Profiles.row (variant p hp) d).subtotal ∧
    coefficient p hp d = (record p hp d).2.2 ∧ coefficient p hp d ≤ worst p hp ∧
    (coefficient p hp d = worst p hp ↔ d = 8) := by
  obtain ⟨⟨raw,sub,c,le,peak,_⟩,⟨_,_,_,_,eq,_,extra,size,hi,roots,calls⟩,_⟩ := audited p hp ok
  refine ⟨eq,size,extra,hi,?_,?_,raw,sub,c,le,peak⟩
  · change Profiles.calls (variant p hp) d * (config (Profiles.schedule (variant p hp) d)).length ≤ 2^64
    delta config
    rw [List.length_map,eq]
    exact roots
  · change Profiles.calls (variant p hp) d * 4 ≤ _
    rw [eq,Nat.mul_comm]
    exact calls

theorem by_occurrence {n} (tag : Verifier.Sets.validCount (variant p hp) n) :
    let rows := Profiles.events (variant p hp) (depth n)
    (rows.map Occurrence.numerator).sum = (record p hp (depth n)).2.1 ∧
    (rows.map (fun r => charge r.work r.numerator)).sum = subtotal p hp (depth n) := by
  obtain ⟨a,b⟩ := SetsFull.transcript_sum p hp tag
  obtain ⟨_,_,_,_,_,_,raw,_⟩ := accounts p hp ((count_depth _ _).mp tag).2
  exact ⟨a.trans raw,b⟩

theorem peaks :
    worst MLDSA.Spec.p65 Rows.Parametric.wide65 = 57728599664542145256 ∧
    worst MLDSA.Spec.p87 Rows.Parametric.wide87 = 57728599664544387255 := ⟨rfl,rfl⟩

theorem floor_bits {n} (tag : Verifier.Sets.validCount (variant p hp) n) :
    coefficient p hp (depth n) ≤ worst p hp ∧
    (coefficient p hp (depth n) = worst p hp ↔ 129 ≤ n ∧ n ≤ 256) ∧
    2^65 < worst p hp ∧ worst p hp ≤ 2^66 ∧ 192-66 = (126:ℕ) := by
  obtain ⟨a,b,lo,hi⟩ := SetsFull.coefficient_floor p hp tag
  exact ⟨a,b,lo,hi,by decide⟩

end MldsaGkr.Security128.SetsInner
