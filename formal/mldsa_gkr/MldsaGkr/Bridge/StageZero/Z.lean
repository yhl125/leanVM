import MldsaGkr.Bridge.RDExport
import MldsaGkr.Bridge.StageZero.Boundary
import MldsaGkr.Bridge.Frame

namespace MldsaGkr.Bridge.StageZero
open MldsaGkr.Lattice MldsaGkr.Rows MldsaGkr.Rows.Gates MLDSA.Spec MLDSA.Lemmas.ZEncoding Records

/-- ResponseBits and ResponseResidue wiring, with acceptance on the very columns used to read zc. -/
structure ZRows {P : Nat} {i : Fin P} (g : Stack P) (B : Boundary i) : Prop where
  responseBits : ∀ j t (b : Fin 18), zdCol g i j t b = sourceBit g i .sig
    ⟨256 + 18*(256*j.val+t.val) + b.val, by change _ < 8*2420; lia⟩
  accept : ∀ j t, let col := zdCol g i j t
    (Response col).accepts (wires col 18 100) (fun _ => True)
  responseResidue : ∀ j t (b : Fin 23), bfBit B (zMember j) t b = (zc (zdCol g i j t))[b.val]!

/-- Evaluate both 24-bit subtractions before taking the selected low 23 bits. -/
theorem zd_port (col : Nat → Bool)
    (valid : (Response col).accepts (wires col 18 100) (fun _ => True)) :
    (79 ≤ bitValue col 18 ∧ bitValue col 18 ≤ 262065) ∧
    zc col = bits (((131072 : ℤ) - bitValue col 18 : ℤ) : Zq).val 23 := by
  let f := bitValue col 18
  have hf : f < 262144 := bitValue_lt col 18
  have hw : wires col 0 18 = bits f 18 := by
    apply List.map_congr_left
    intro b hb
    simpa using (bitValue_testBit col 18 b (List.mem_range.mp hb)).symm
  obtain ⟨zero, read⟩ := accepted_eval valid
  constructor
  · simp only [Response, Program.eval_allocate, zd, hw, Program.eval_bind, Program.eval_pure,
      constant_bits] at zero
    simp (disch := simp) only [eval_sub, value_bits] at zero
    have hnot (b : Bool) : (~~~b) = !b := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      hnot, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at zero
    norm_num1 at zero
    change 79 ≤ f ∧ f ≤ 262065
    lia
  rw [zc, read]
  simp only [Response, Program.eval_allocate, zd, hw, Program.eval_bind, Program.eval_pure, constant_bits]
  simp (disch := simp) only [eval_sub, value_bits, bits_take, eval_mux]
  have lookup (a b : List Bool) : port "zc" [("f",a),("zc",b)] = b := rfl
  simp only [lookup]
  have val := ZMod.val_intCast (n := q) ((131072 : ℤ) - f)
  have hwidth := ZMod.val_lt (((131072 : ℤ) - f : ℤ) : Zq)
  change _ = bits (((131072 : ℤ) - f : ℤ) : Zq).val 23
  change _ = _ % 8380417 at val
  change _ < 8380417 at hwidth
  norm_num1
  rw [Nat.mod_eq_of_lt hf]
  have hu : (25288705 - f) % 16777216 = 8511489-f := by lia
  rw [hu]
  simp only [decide_eq_true_eq]
  split_ifs
  all_goals apply (bits_mod _ 23).symm.trans
  all_goals apply congrArg (fun n => bits n 23)
  · have hz : (131072 - (f : ℤ)) % 8380417 = 131072 - f := Int.emod_eq_of_lt (by lia) (by lia)
    rw [hz] at val
    lia
  · have hz : (131072 - (f : ℤ)) % 8380417 = 8511489 - f := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by lia) (by lia)]
      lia
    rw [hz] at val
    lia

/-- The z output of the four ML-DSA specification block decodes on RAW_SIG bytes [32,2336). -/
def ResponseDecoded {P : Nat} (g : Stack P) (i : Fin P) (z : IntPolyVec l) : Prop :=
  ∀ j : Fin l, BitUnpack ((zBytes g i).val.extract (576*j.val) (576*(j.val+1)))
    (γ₁-1) γ₁ = some z[j.val]

theorem zDecoded_of_sig {P : Nat} {i : Fin P} {g : Stack P}
    {ctilde : Bytes} {z : IntPolyVec l} {h : Hint}
    (hs : sigDecode (readField g i .sig) = some (ctilde,z,h)) : ResponseDecoded g i z :=
  ((sigDecode_shape _ (raw_lengths g i).2.2 _ _ _).mp hs).2.1

private theorem decoded_z {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}
    (rows : ZRows g B) {z : IntPolyVec l} (decoded : ResponseDecoded g i z) (j : Fin 4) (t : Fin 256) :
    (z.get j).get t = (131072 : ℤ) - bitValue (zdCol g i j t) 18 := by
  let v := zBytes g i
  have block := decoded j
  have dec := decodeZ_bitUnpack v.val v.property j j.isLt
  rw [getElem!_pos (decodeZ v.val) j.val j.isLt] at dec
  have poly : z[j.val] = (decodeZ v.val)[j.val] := Option.some.inj (block.symm.trans dec)
  change z[j.val][t.val] = _
  rw [poly]
  simp only [decodeZ, Vector.getElem_ofFn]
  have eq : bitValue (zColumns v j t) 18 = bitValue (zdCol g i j t) 18 :=
    bitValue_congr 18 fun b hb => (raw_z g i j t ⟨b,hb⟩).trans (rows.responseBits j t ⟨b,hb⟩).symm
  exact congrArg (fun x : Nat => (131072 : ℤ) - x) eq

/-- The integer carried by W is already the canonical representative of the signed decode. -/
theorem z_coefficient {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}
    (rows : ZRows g B) {z : IntPolyVec l} (decoded : ResponseDecoded g i z) (j : Fin 4) (t : Fin 256) :
    B.W (zMember j) 0 t = (((z.get j).get t : Zq).val : ℤ) := by
  rw [bfWord, decoded_z rows decoded]
  let col := zdCol g i j t
  let x : Zq := ((131072 : ℤ) - bitValue col 18 : ℤ)
  have small : x.val < 2^23 := Nat.lt_trans (ZMod.val_lt x) (by decide : q < 2^23)
  apply congrArg Nat.cast
  apply Eq.trans _ (bitValue_of_testBit x.val 23 small)
  apply bitValue_congr
  intro b hb
  rw [rows.responseResidue j t ⟨b,hb⟩, (zd_port _ (rows.accept j t)).2]
  simp [bits, getElem!_pos, hb, x, col]

theorem z_signed {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}
    (rows : ZRows g B) {z : IntPolyVec l} (decoded : ResponseDecoded g i z) (j : Fin 4) (t : Fin 256) :
    centered (B.W (zMember j) 0 t : Zq) = (z.get j).get t ∧ |(z.get j).get t| ≤ 130993 := by
  have signed := decoded_z rows decoded j t
  have ⟨lo, hi⟩ := (zd_port _ (rows.accept j t)).1
  have bound : -130993 ≤ (z.get j).get t ∧ (z.get j).get t ≤ 130993 := by lia
  refine ⟨?_, abs_le.mpr bound⟩
  rw [z_coefficient rows decoded, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact centered_z _ (by change -131071 ≤ _ ∧ _ ≤ 131072; lia)

theorem z_input {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}
    (rows : ZRows g B) {z : IntPolyVec l} (decoded : ResponseDecoded g i z) (j : Fin 4) :
    inputPoly (B.W (zMember j)) = toRq (z.get j) := by
  apply Vector.ext
  intro t ht
  simp only [inputPoly, toRq, Vector.getElem_ofFn, Vector.getElem_map]
  change (B.W (zMember j) 0 (⟨t,ht⟩ : Fin 256) : Zq) = _
  rw [z_coefficient rows decoded j ⟨t,ht⟩]
  simp [Vector.get]
  rfl

end MldsaGkr.Bridge.StageZero
