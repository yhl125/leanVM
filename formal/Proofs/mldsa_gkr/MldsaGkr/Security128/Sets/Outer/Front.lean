import MldsaGkr.Security128.Sets.Image
import MldsaGkr.Security128.Sets.Outer.Ladder
import MldsaGkr.Security128.Outer.Front
import LeanVM.Protocol.EndToEnd.Complete.Small

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front
open MldsaGkr.Security128.Outer MldsaGkr.Contraction.Sets
open scoped ENNReal

variable {im : Image} {a : Node} {prog : LeanIsaProgram} {input : PublicInput}

/-- Committed words for a leaf or merge, including the bytecode counters. -/
def committed (s : Sizes) : ℕ :=
  2^21 + 4 * 2^s.logMem + 15 * 2^s.τ 0 + 15 * 2^s.τ 1 +
    8 * 2^s.τ 2 + 15 * 2^s.τ 3 + 14 * 2^s.τ 4 + 99 * 2^s.τ 5

theorem size_window (st : CommonStatement im a prog input) (s : Sizes) :
    (verifierLayout prog s).stackLog = max (Nat.clog 2 (committed s)) 16 ∧
    (s.Admissible prog ↔ 1 ≤ s.logMem ∧ s.logMem ≤ 30 ∧ (∀ j, s.rows j ≤ 2^30) ∧
      committed s ≤ 2^30) := by
  have eq : (LeanIsa.blocks prog s).total = committed s := by
    rw [Complete.blocks_total_eq,(program_facts st).2.2.2.1,pow_add]
    delta committed
    ring
  constructor
  · rw [stackLog_verifierLayout]
    delta leanIsaμ
    rw [eq]
    rfl
  · delta Sizes.Admissible
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← eq]
    exact ⟨fun h => (blocks_fits prog s).trans (Nat.pow_le_pow_right (by decide) h),
      Complete.leanIsaμ_le_of_total_le⟩

theorem row_bounds (st : CommonStatement im a prog input) {s : Sizes} (h : s.Admissible prog) :
    2 ^ s.logMem ≤ 2^28 ∧
    s.rows 0 + s.rows 1 + s.rows 2 + s.rows 3 + s.rows 4 + s.rows 5 ≤ 2^27 := by
  have fit : committed s ≤ 2^30 := ((size_window st s).2.mp h).2.2.2
  delta committed at fit
  have := s.rows_le 0
  have := s.rows_le 1
  have := s.rows_le 2
  have := s.rows_le 3
  have := s.rows_le 4
  have := s.rows_le 5
  omega

/-- Use the actual size reads. No restriction to an honest announcement. -/
theorem announced (st : CommonStatement im a prog input)
    {l : List Ev} {v : Verifier.Layout × ℕ}
    (read : (readAnnouncedSizes im.bytecode).after l = some (.ret v)) :
    v.1.logBytecode = 21 ∧ CertifiedShape v.1.stackLog v.2 ∧
      ∃ s, Sound.Good prog v s ∧ l = (announce s v.2).map Ev.read := by
  rw [← st.words] at read
  obtain ⟨s,good,reads⟩ := Sound.good_of_readSizes read
  refine ⟨?_,ladder good.2.2,s,good,reads⟩
  rw [good.1]
  exact (program_facts st).2.2.2.1

theorem front_bounds (st : CommonStatement im a prog input) {s : Sizes} {v : Verifier.Layout × ℕ}
    (good : Sound.Good prog v s) :
    let L := listMax₀ v.1.stackLog v.2
    publicInputDigest input = publicDigest commonIV a.declared a.da a.deferred ∧
    pubLead L ≤ cap ∧ (L : ℝ≥0∞) * KeccakGkr.errE 92 ≤ cap ∧ oodError L v.1.stackLog ≤ cap := by
  have hl := listMax₀_le good.2.2
  obtain ⟨_,_,_,_,_,_,_,pub,_,keccak,_⟩ := Security128.Outer.frontErrors good.2.1 hl
  exact ⟨st.digest,pub,keccak,Security128.Outer.oodError_le hl good.2.2.2.1⟩

end MldsaGkr.Security128.Sets.Outer
