import MldsaGkr.Bridge.StageZero.Z
import MldsaGkr.Bridge.StageZero.T1
import MldsaGkr.Bridge.RDExport

namespace MldsaGkr.Bridge.StageZero
open MldsaGkr.Lattice MldsaGkr.Rows MLDSA.Spec MLDSA.Lemmas.ZEncoding Records

variable {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}

/-- Integer assembled from the 23 primary planes of Rounding, before any field cast. -/
def rdValue (g : Stack P) (i : Fin P) (a : Fin 1024) :=
  bitValue (fun b => planeBit g i 1447936 b a) 23

def RDWiring (g : Stack P) (B : Boundary i) : Prop :=
  ∀ r t (b : Fin 23), bfBit B (wMember r) t b = planeBit g i 1447936 b (rowAddr r t)

theorem rd_word (wire : RDWiring g B) (r : Fin 4) (t : Fin 256) :
    B.W (wMember r) 0 t = (rdValue g i (rowAddr r t) : ℤ) := by
  rw [bfWord]
  exact congrArg Nat.cast (bitValue_congr _ fun b hb => wire r t ⟨b,hb⟩)

theorem rd_result (r : Fin 4) (t : Fin 256)
    (valid : let col := (rdRow g i (rowAddr r t)).getLsbD
      (Rounding col).accepts (wires col 48 141) (fun _ => True)) :
    let col := (rdRow g i (rowAddr r t)).getLsbD
    let rows : CommittedRounding := fun a b => rdRow g i (rowAddr a b)
    rdValue g i (rowAddr r t) < q ∧
      ((rdDigits rows r t).toNat : ℤ) = UseHint (col 23) (rdValue g i (rowAddr r t) : Zq) := by
  let rows : CommittedRounding := fun r t => rdRow g i (rowAddr r t)
  let col := (rows r t).getLsbD
  let x := rdValue g i (rowAddr r t)
  let hi := bitValue (fun b => col (24+b)) 6
  let v := bitValue (fun b => col (30+b)) 18
  have primary (b : Nat) (hb : b < 48) : col b = rdColumns x (col 23) hi v b := by
    unfold rdColumns
    split_ifs with h₁ h₂ h₃
    · dsimp only [x, rdValue]
      rw [bitValue_testBit _ _ _ h₁]
      exact rdRow_bit _ _ _ _ (by lia)
    · rw [h₂]
    · rw [bitValue_testBit _ _ _ (by lia : b-24 < 6)]
      congr 1; lia
    · rw [bitValue_testBit _ _ _ (by lia : b-30 < 18)]
      congr 1; lia
  exact rd_digits_useHint rows r t x hi v (col 23) (bitValue_lt _ _) (bitValue_lt _ _)
    (bitValue_lt _ _) primary valid

theorem rd_input (zrows : ZRows g B) (twire : T1Wiring g B) (rwire : RDWiring g B)
    {ρ ctilde : Bytes} {z : IntPolyVec l} {t1 : IntPolyVec k} {h : Hint}
    (hs : sigDecode (readField g i .sig) = some (ctilde,z,h))
    (hp : pkDecode (readField g i .pk) = some (ρ,t1))
    (AcceptedOutput : Fin 4096 → ℤ) (K : Fin 1024 → ℤ)
    (bf : ∀ p, Residuals (B.W p) (B.k' p) (B.ep p) (B.em p))
    (pw : MldsaGkr.Lattice.Pointwise B.W AcceptedOutput K)
    (challengePolynomial : inputPoly (B.W 12) = toRq (SampleInBall ctilde))
    (ah : ∀ r j f, (AcceptedOutput (matrixAddr r j f) : Zq) = (samples ρ r j).get f)
    (r : Fin 4) (t : Fin 256)
    (valid : let col := (rdRow g i (rowAddr r t)).getLsbD
      (Rounding col).accepts (wires col 48 141) (fun _ => True)) :
    B.W (wMember r) 0 t = (rdValue g i (rowAddr r t) : ℤ) ∧
      rdValue g i (rowAddr r t) = (((wApprox ρ ctilde z t1).get r).get t).val := by
  refine ⟨rd_word rwire r t, ?_⟩
  have eq := lattice_core B.W B.k' B.ep B.em AcceptedOutput K (fun a => (rdValue g i a : ℤ))
    ρ ctilde z t1 bf pw (z_input zrows (zDecoded_of_sig hs)) (rd_word rwire) (t1_input twire hp) challengePolynomial ah r t
  rw [← eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (rd_result r t valid).1]

end MldsaGkr.Bridge.StageZero
