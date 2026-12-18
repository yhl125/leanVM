import MldsaGkr.Soundness.EveryN

/-! Attribute the two shared messages without splitting their escape events.
    Each entry in a group contributes its numerator on each repetition. -/
namespace MldsaGkr.Security128

open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open MldsaGkr.Verifier
open scoped ENNReal

structure Group where
  parts : List (String × ℕ)
  repetitions : ℕ

def single (key : String) (fee : ℕ) (count : ℕ := 1) : Group := ⟨[(key, fee)], count⟩

def family (prefixName : String) (k : ℕ) (pw : Bool) : List Group :=
  let widths := if pw then [340,2865,1112,759,522,364,261,190,146,116,94,87,51]
                else [128,167,227,234,236,236,194,146,74]
  single (prefixName ++ "_start") (k + if pw then 6 else 7) ::
    widths.zipIdx.flatMap fun (width,i) =>
      if !pw && i == 3 then [single (prefixName ++ "_selector") 3 10]
      else [single (prefixName ++ "_rmfe") 92, single (prefixName ++ "_pack") 3 (k-4),
        single (prefixName ++ "_position") 3 (Ledger.ceilLog2 width),
        ⟨[(prefixName ++ "_beta",2)] ++ (if pw && i == 0 then [("linear_mix",k-10+704)] else []),1⟩]

def groups (p : ℕ) : List Group :=
  let ds := [13,9,7,12,6,10].map (p + ·)
  [single "product_beta" (5720 * 2^p),
   single "product_normalized" 3 ((ds.map pairs).sum),
   single "product_y" 1 (ds.sum - 1),
   ⟨[("product_y",1),("row_mix",p+470)],1⟩,
   single "row_round" 4 (p+14), single "keccak_instance" (p+7),
   single "keccak_lanes_segment" 6, single "keccak_rmfe" 92 12,
   single "keccak_pack_segment" 3 (12*(p+4)), single "keccak_position" 3 132,
   single "keccak_beta_gamma" 4 12, single "keccak_step" 2 (p+7),
   single "keccak_slot" 2 6, single "linear_round" 2 (p+22)] ++
    family "BF8" (p+13) false ++ family "BF4" (p+12) false ++
    family "BF1" (p+10) false ++ family "PW" (p+10) true

/-- Name, negative exponent (in absolute value), repetition ceiling. -/
def frontBudget : List (String × ℕ × ℕ) := [
  ("product_beta", 155, 1),
  ("product_normalized", 190, 3285),
  ("product_y", 192, 201),
  ("row_mix", 183, 1),
  ("row_round", 190, 38),
  ("keccak_instance", 187, 1),
  ("keccak_lanes_segment", 189, 1),
  ("keccak_rmfe", 185, 12),
  ("keccak_pack_segment", 190, 336),
  ("keccak_position", 190, 132),
  ("keccak_beta_gamma", 190, 12),
  ("keccak_step", 191, 31),
  ("keccak_slot", 191, 6),
  ("linear_mix", 182, 1),
  ("linear_round", 191, 46),
  ("BF8_start", 186, 1),
  ("BF8_rmfe", 185, 8),
  ("BF8_pack", 190, 264),
  ("BF8_position", 190, 62),
  ("BF8_beta", 191, 8),
  ("BF8_selector", 190, 10),
  ("BF4_start", 186, 1),
  ("BF4_rmfe", 185, 8),
  ("BF4_pack", 190, 256),
  ("BF4_position", 190, 62),
  ("BF4_beta", 191, 8),
  ("BF4_selector", 190, 10),
  ("BF1_start", 186, 1),
  ("BF1_rmfe", 185, 8),
  ("BF1_pack", 190, 240),
  ("BF1_position", 190, 62),
  ("BF1_beta", 191, 8),
  ("BF1_selector", 190, 10),
  ("PW_start", 186, 1),
  ("PW_rmfe", 185, 13),
  ("PW_pack", 190, 390),
  ("PW_position", 190, 113),
  ("PW_beta", 191, 13)]

def Group.row (g : Group) : ℕ × ℕ × ℕ := ((g.parts.map Prod.snd).sum,0,g.repetitions)

def triple (r : Price) := (r.numerator,r.work,r.repetitions)

def uses (p : ℕ) := (groups p).flatMap fun g =>
  g.parts.map fun (key,d) => (key,d,g.repetitions)

def fitsBudget (p bits limit : ℕ) (key : String) : Bool :=
  let xs := (uses p).filter (·.1 == key)
  !xs.isEmpty && xs.all (fun x => decide (x.2.1 * 2^bits ≤ 2^192)) &&
    decide ((xs.map (·.2.2)).sum ≤ limit)

def frontOK (p : ℕ) : Bool :=
  ((groups p).map Group.row == (frontPrices p).map triple) &&
    (uses p).all (fun x => frontBudget.any (·.1 == x.1)) &&
    frontBudget.all fun b => fitsBudget p b.2.1 b.2.2 b.1

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem front_checked : (List.range' 4 21).all frontOK = true := by decide +kernel

theorem inDepths {p} (lo : 4 ≤ p) (hi : p ≤ 24) : p ∈ List.range' 4 21 :=
  List.mem_range'.mpr ⟨p-4,by omega,by omega⟩

theorem front128 {p} (lo : 4 ≤ p) (hi : p ≤ 24) :
    (groups p).map Group.row = (frontPrices p).map triple ∧
    (∀ x ∈ uses p, frontBudget.any (·.1 == x.1) = true) ∧
    ∀ b ∈ frontBudget, fitsBudget p b.2.1 b.2.2 b.1 = true := by
  have h := List.all_eq_true.mp front_checked p (inDepths lo hi)
  simp only [frontOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Recover the individual cap and the total number of uses from a named allocation. -/
theorem front_use {p b m : ℕ} {key : String} (lo : 4 ≤ p) (hi : p ≤ 24)
    (h : (key,b,m) ∈ frontBudget) :
    let xs := (uses p).filter (·.1 == key)
    xs ≠ [] ∧ (∀ x ∈ xs, x.2.1 * 2^b ≤ 2^192) ∧ (xs.map (·.2.2)).sum ≤ m := by
  have ok := (front128 lo hi).2.2 _ h
  simp only [fitsBudget, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq] at ok
  exact ⟨fun he => by have := ok.1.1; rw [he] at this; contradiction, ok.1.2, ok.2⟩

/-- At every reachable group the existing certificate supplies an actual row
    of the ledger. Followers are included in the row before discounting. -/
theorem per_prefix {n : ℕ} (tag : validCount n) {d h q}
    (reach : (program n (generated (depth n)) d).Reachable h) (boundary : Boundary h)
    (after : (program n (generated (depth n)) d).after h = some q) (start : StartsGroup q) :
    let s := generated (depth n)
    ∃ r ∈ prices s s.ℓ₀, 0 < r.repetitions ∧ r.work = grindBits h ∧
      (cert n s d).ε h ≤ rawError r.numerator ∧
      ((cert n s d).D h → esc (cert n s d).D h q ≤ rawError r.numerator) := by
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  obtain ⟨_,row,_,_,mem,bits,_,price,escape⟩ :=
    aligned_group (header_of_tag tag.2) hs reach boundary after start
  obtain ⟨r,hr,hw,hnum,hpos⟩ := Census.occurrence_class (depth_ge n) hs mem
  exact ⟨r,hr,hpos,hw.trans bits,hnum.symm ▸ price,hnum.symm ▸ escape⟩

end MldsaGkr.Security128
