/- Adapted from leanVM, Protocol/Whir/Params/Deployed.lean (MIT / Apache-2.0). -/
import Common.Linear
import LeanVM.Protocol.Whir.Params.Iface
import LeanVM.Protocol.Whir.Params.Slack

/-! The verifier still consumes Whir.ladder. Only the head Johnson slack changes.
    Check the stock conditions as well as the sharper integer comparison for each group. -/
namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Params (Cert listOf junkCert mkCode mkCode_eq foldOf code_facts
  roundBoundsZero foldOf_eq_zero eQuery_eq eQuery_lt_one eOod_eq div_card)
open scoped ENNReal

def units : ℕ := 15959808721184167654
noncomputable def cap : ℝ≥0∞ := units * (2 : ℝ≥0∞)⁻¹ ^ 192

theorem cap_le : cap ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  have hu : (units : ℝ≥0∞) ≤ 7 * 2 ^ 61 := by exact_mod_cast (by decide : units ≤ 7 * 2^61)
  calc cap ≤ 7 * 2 ^ 61 * (2 : ℝ≥0∞)⁻¹ ^ (61 + 131) := mul_le_mul_left hu _
    _ = _ := by rw [mul_assoc, Common.two_pow_mul_inv_pow]

theorem cap_msg : cap ≤ εmsg :=
  Params.natMul_inv_pow_le (by decide : units * 2^securityBits ≤ 2^192)

theorem div_le {N : ℕ} (h : N ≤ units) : (N : ℝ≥0∞) / Fintype.card E ≤ cap := by
  rw [div_card]
  exact mul_le_mul_left (Nat.cast_le.mpr h) _

def certsOf (μ R : ℕ) : List Cert :=
  match Params.certsOf μ R with
  | [] => []
  | c :: cs => {c with e := c.e / 2} :: cs

def certOf (μ R i : ℕ) : Cert := (certsOf μ R).getD i junkCert

def queryOK (c : Cert) (q L : ℕ) : Prop :=
  (c.thrHi - 1)^q * 2^192 + (q+1)*L*c.n^q ≤ units * 2^Whir.queryGrindingBits * c.n^q

instance (c : Cert) (q L : ℕ) : Decidable (queryOK c q L) := by unfold queryOK; infer_instance

def levelChecks (κ : ℕ) (c : Cert) (cfg : Whir.Level) : Bool :=
  Params.levelChecks κ c cfg &&
    decide (2 * listOf c + 2 ^ (cfg.fold - 1) * c.excHi ≤ units) &&
    decide (queryOK c cfg.queries 0)

def chainChecks : ℕ → List Cert → List Whir.Level → Bool
  | κ, [c], [cfg] => levelChecks κ c cfg
  | κ, c :: c' :: rest, cfg :: cfg' :: crest =>
    levelChecks κ c cfg && decide (queryOK c cfg.queries (listOf c')) &&
      decide ((listOf c').choose 2 * c.κ ≤ units) &&
      decide (1 ≤ c.κ) && chainChecks c.κ (c' :: rest) (cfg' :: crest)
  | _, _, _ => false

set_option maxHeartbeats 600000
def shapeOK (μ R : ℕ) : Bool :=
  match Whir.ladder μ R, certsOf μ R with
  | some cfg, c :: rest =>
    chainChecks μ (c :: rest) cfg && decide (c.R = R) &&
      decide (cfg.head?.map (·.fold) = some EndToEnd.laneBits) && decide (listOf c ≤ 2 ^ 12) &&
      decide ((Verifier.maxStackedClaims + 1) * listOf c ≤ 2 ^ 64)
  | _, _ => false

/-- **Every admissible shape passes.** -/
theorem shapeOK_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    shapeOK μ R = true := by
  decide +kernel

def codesOf (μ R : ℕ) (i : ℕ) : LevelCode := mkCode (certOf μ R i) (foldOf μ R i)

/-- Level 0's threshold of a shape. -/
def thr0Of (μ R : ℕ) : ℕ := (codesOf μ R 0).A

/-- Level 0's list bound. -/
def listMax₀ (μ R : ℕ) : ℕ := (codesOf μ R 0).listMax

theorem codesOf_fold (μ R i : ℕ) : (codesOf μ R i).ℓ = foldOf μ R i := by
  unfold codesOf mkCode
  split_ifs <;> rfl

theorem stock_checks : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    Params.chainChecks μ (certsOf μ R) ((Whir.ladder μ R).getD []) = true ∧
    listMax₀ μ R ≤ 254 := by decide +kernel

/-- One query group, including the next batching challenge before the single discount. -/
theorem discounted {P : LevelCode} {q L : ℕ}
    (h : (P.A-1)^q * 2^192 + (q+1)*L*(2^(P.κ+P.R))^q ≤
        units * 2^Whir.queryGrindingBits * (2^(P.κ+P.R))^q) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
      (eQuery P q + (((q+1)*L : ℕ) : ℝ≥0∞) / Fintype.card E) ≤ cap := by
  rw [eQuery_eq, div_card]
  rw [← pow_mul] at h
  generalize (P.A-1)^q = a at h ⊢
  generalize (q+1)*L = b at h ⊢
  generalize (P.κ+P.R)*q = K at h ⊢
  have hinv (m : ℕ) : (2 : ENNReal) ^ m * 2⁻¹ ^ m = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hsum : (a : ENNReal) * 2⁻¹ ^ K + (b : ENNReal) * 2⁻¹ ^ 192 =
      ((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) * 2⁻¹ ^ (K + 192) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    calc (a : ENNReal) * 2⁻¹ ^ K + (b : ENNReal) * 2⁻¹ ^ 192 =
        (a : ENNReal) * 2⁻¹ ^ K * (2 ^ 192 * 2⁻¹ ^ 192) + (b : ENNReal) * 2⁻¹ ^ 192 *
          (2 ^ K * 2⁻¹ ^ K) := by rw [hinv, hinv, mul_one, mul_one]
      _ = _ := by ring

  rw [hsum]
  have hm := Nat.cast_le (α := ℝ≥0∞) |>.mpr h
  refine (mul_le_mul_right (mul_le_mul_left hm _) _).trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    pow_add (2⁻¹ : ℝ≥0∞) K, cap]
  calc _ = (units : ℝ≥0∞) * (2 ^ Whir.queryGrindingBits * (2⁻¹ : ℝ≥0∞)^Whir.queryGrindingBits) *
          (2^K * (2⁻¹ : ℝ≥0∞)^K) * (2⁻¹ : ℝ≥0∞)^192 := by ring
    _ = _ := by rw [hinv, hinv, mul_one, mul_one]

structure LevelFacts (κprev : ℕ) (c : Cert) (cfg : Whir.Level) : Prop
    extends Params.LevelFacts κprev c cfg where
  foldCap : 2 * listOf c + 2 ^ (cfg.fold - 1) * c.excHi ≤ units
  queryCap : queryOK c cfg.queries 0

theorem levelFacts_of {κprev : ℕ} {c : Cert} {cfg : Whir.Level}
    (h : levelChecks κprev c cfg = true) : LevelFacts κprev c cfg := by
  simp only [levelChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Params.levelFacts_of h.1.1, h.1.2, h.2⟩

noncomputable def roundBoundsMk {κprev : ℕ} {c : Cert} {cfg : Whir.Level}
    (F : LevelFacts κprev c cfg) : RoundBounds (mkCode c cfg.fold) cap := by
  rw [mkCode_eq F.hR]
  exact
    { mca := c.excHi
      hline := fun _ ↦ c.lineExact F.ok _
      gap := fun _ ↦ F.hgap
      eF := fun _ ↦ div_le F.foldCap
      eF1 := fun _ ↦ Params.div_card_lt_one F.hF }

theorem finalOK_of {κprev : ℕ} {c : Cert} {cfg : Whir.Level} (F : LevelFacts κprev c cfg) :
    FinalOK (mkCode c cfg.fold) cfg.queries cap := by
  rw [mkCode_eq F.hR]
  refine ⟨Nat.one_le_of_lt (Cert.D_lt_thrHi F.ok), ?_, eQuery_lt_one F.hq, ?_⟩
  · have h := discounted (P := ⟨c.κ, c.R, cfg.fold, c.thrHi, F.h64, F.ok.hR⟩)
      (q := cfg.queries) (L := 0) F.queryCap
    simpa using h
  · rw [eTail, show (2 : ENNReal) = ((2 : ℕ) : ENNReal) by norm_num]
    exact div_le (by decide)

theorem midOK_of {κprev : ℕ} {c c' : Cert} {cfg cfg' : Whir.Level} (F : LevelFacts κprev c cfg)
    (F' : LevelFacts c.κ c' cfg')
    (hl : queryOK c cfg.queries (listOf c'))
    (ho : (listOf c').choose 2 * c.κ ≤ units) (h1 : 1 ≤ c.κ) :
    MidOK (mkCode c cfg.fold) (mkCode c' cfg'.fold) cfg.queries cap := by
  have ho' : (2 : ENNReal)⁻¹ ^ 0 * eOod (mkCode c cfg.fold) (mkCode c' cfg'.fold) ≤ cap := by
    rw [pow_zero, one_mul, eOod_eq (by rw [mkCode_eq F.hR]; exact h1),
      (code_facts F.hR).1, (code_facts F'.hR).2.2.2.2.2]
    exact div_le ho
  rw [mkCode_eq F.hR, mkCode_eq F'.hR] at *
  refine { hκ := ?_, hℓ := F.hfold, hA := Nat.one_le_of_lt (Cert.D_lt_thrHi F.ok),
           gap := F'.hgap, eO := by simpa using ho', eO1 := lt_of_le_of_lt (by simpa using ho') ?_,
           eQ := discounted hl, eQ1 := eQuery_lt_one F.hq }
  · have := F'.hκ; dsimp only; omega

  · exact cap_msg.trans_lt EndToEnd.Front.εmsg_lt_one

end MldsaGkr.Security128.Outer
