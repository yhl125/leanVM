import MldsaGkr.Bridge.InnerRelation.Physical
import MldsaGkr.Bridge.SamplerOperands
import MldsaGkr.Bridge.SignatureHash

namespace MldsaGkr.Bridge.PositionVerify
open MldsaGkr.Lattice MldsaGkr.Rows MLDSA.Spec MLDSA.Lemmas.ZEncoding
open Records StageZero MatrixBinding SamplerStreams BatchConclusion

/-- the batch verification conclusion for a real or padding position of the same bounded,
    interleaved stack. -/
theorem verify_internal_of_rows {sh : StatementTree.Shape} {D} {a : Stack sh.size}
    (size : sh.size ≤ 2^24) (good : InnerRelation.PhysicalGood sh D a) (j : Fin sh.size) :
    verifyInternal (readField a j .pk)
      (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1) ++ BytesToBits (readField a j .msg))
      (readField a j .sig) = true := by
  let g := reindex sh.pow_depth a
  let i := PhysicalKeccak.pos sh j
  have cap : 2^sh.depth ≤ 2^24 := sh.pow_depth.symm ▸ size
  have read (f : Field) : readField g i f = readField a j f := readField_reindex sh.pow_depth a j f
  rw [← read, ← read, ← read]
  have words : wordView g = PhysicalKeccak.stack sh a := wordView_reindex sh.pow_depth a
  obtain ⟨tr, mu, ch⟩ := PhysicalKeccak.signature_wiring good.keccak j
  obtain ⟨matrix, ball⟩ := PhysicalKeccak.sampler_wiring good.keccak j
  rw [← words] at tr mu ch matrix ball
  have row t := ConstraintWiring.row_of_cube g i t (good.cubes i t)
  have pin := good.pins i
  obtain ⟨zrows, rdAccept, highBits, messagePrefix⟩ :=
    ConstraintWiring.record_wiring (row .zd) (row .rd)
      (pin .responseBits) (pin .highBits) (pin .messagePrefix)
  obtain ⟨xa, sc, bytes, sb⟩ := ConstraintWiring.sampler_rows (row .xa) (row .sc)
    (fun r hr => row .sb r (by
      change r < 16384
      lia))
    (pin .matrixCandidate) (pin .matrixCounter) (pin .challengeByte)
    (pin .challengeCounter) (pin .signBit) (pin .challengeRecurrence)
  have hintRows := ConstraintWiring.hint_rows (row .he 0 (by decide)) (row .hd)
    (pin .hintIndex) (pin .hintEndpoint)
  have type1 := PhysicalProducts.matrix_product g cap good.matrix
  have type2 := PhysicalProducts.ball_product g cap good.ball
  have type3 := PhysicalProducts.hint_product g cap good.hint
  let B := PhysicalGadgets.boundary g i
  obtain ⟨_, twire, rwire, challengePolynomial⟩ := PhysicalGadgets.stage_zero_gathers g i
  obtain ⟨pkLen, _, sigLen⟩ := raw_lengths g i
  obtain ⟨t1, hp, _⟩ := pkDecode_shape _ pkLen
  obtain ⟨h, hintDecode, hintBit⟩ := CommittedHint.hint_of_rows g i hintRows type3
  let body := zBytes g i
  let z := decodeZ body.val
  let c := (readField g i .sig).extract 0 32
  have blocks : ResponseDecoded g i z := by
    intro j
    simpa only [getElem!_pos (decodeZ body.val) j.val j.isLt] using
      decodeZ_bitUnpack body.val body.property j j.isLt
  have hs := (sigDecode_shape _ sigLen c z h).mpr ⟨rfl, blocks, hintDecode⟩
  have norm : vectorInfinityNorm (z.map toRq) < γ₁-β := by
    apply (residue_norm_iff_coeff_bound z (decodeZ_inRange _)).mpr
    intro r hr j hj
    rw [getElem!_pos z r hr, getElem!_pos z[r] j hj]
    exact (z_signed zrows blocks ⟨r,hr⟩ ⟨j,hj⟩).2
  have bf := Gadget.bf_binds i B.rows B.W B.k' B.ep B.em B.ports
    (InnerRelation.bf_live g good.bf i)
  let K := PhysicalGadgets.K g i
  have pw := Gadget.pw_binds i (PhysicalGadgets.pwRows g) B.W _ K
    (PhysicalGadgets.pw_ports_of_stack g i) (InnerRelation.pw_live g good.pw i)
  let w := wApprox ((readField g i .pk).extract 0 32) c z t1
  have digits : rdCoefficients (rdDigits (CommittedHint.rdRows g i)) =
      h.zipWith (fun hi wi => hi.zipWith UseHint wi) w := by
    apply Vector.ext
    intro r hr
    apply Vector.ext
    intro j hj
    let R : Fin k := ⟨r,hr⟩
    let J : Fin n := ⟨j,hj⟩
    have challenge := SamplerOperands.committed_challenge_input hs cap ball sc bytes type2
      sb challengePolynomial
    have coeff := (rd_input zrows twire rwire hs hp _ K bf pw challenge
      (committed_ah_operand hp cap matrix xa type1) R J (rdAccept R J)).2
    have digit := (rd_result R J (rdAccept R J)).2
    rw [(hintBit R J).1, coeff, ZMod.natCast_zmod_val] at digit
    simp only [rdCoefficients, Vector.getElem_ofFn, Vector.getElem_zipWith]
    exact digit
  have hash := SignatureHash.challenge_eq_prefix (wordView g) i tr mu messagePrefix ch highBits
  dsimp only at hash
  rw [record_eq, record_eq, record_eq, ConstraintWiring.rd_rows_eq, digits] at hash
  rw [verifyInternal_eq_wApprox _ _ _ _ _ _ _ _ hp hs]
  change (decide (vectorInfinityNorm (z.map toRq) < γ₁-β) && (c == _)) = true
  have bytes_eq (a b : Bytes) (eq : a = b) : (a == b) = true :=
    (beq_iff_eq (α := Array UInt8)).mpr (congrArg ByteArray.data eq)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true norm, bytes_eq _ _ hash⟩

end MldsaGkr.Bridge.PositionVerify
