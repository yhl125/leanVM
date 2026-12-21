import MldsaGkr.Proof.Protocol.Physical.RowPorts

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Profiles (Variant layout)
open MldsaGkr.Reduction ProductDescent
open Reduction.RowConstraints (Wire Tap)
open MldsaGkr.Bridge.Sets
open Verifier.Sets (params publicBit rho)
open Rows Rows.Parametric
open Row
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open MLDSA.Lemmas.ZEncoding
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 400000
variable (z : Variant)
private theorem hd_ports (e d : Nat → Bool) (n : Nat) (other : Nat → List Bool) :
    let p := params z
    let a := fun j => if 0 < j ∧ j ≤ p.k then wires e (8*(j-1)) 8 else other j
    let ps := (((hintWords p a (wires d 0 8) (wires d 8 8)
      (bits n 8) (decide (n ≠ 0))).allocate (hintMask p)).read d 16).2
    ps = hdPorts z (shared (8*p.k) e d) (publicBit z .hd n) := by
  dsimp only
  cases z <;> kernel_rfl

private theorem hd_read (x : View) (s : Fin 128) :
    let ps := ((Reduction.Sets.hintProgram (params z) x s).read (hd (params z) x s) 16).2
    let c := column z x .hd s.val
    let u := publicBit z .hd s.val
    entry ps = if enabled z .hd c u then
      some (bitValue (rankAt z .hd c u) 3,bitValue (byteAt z .hd c) 8) else none := by
  let ps := ((Reduction.Sets.hintProgram (params z) x s).read (hd (params z) x s) 16).2
  let c := column z x .hd s.val
  let u := publicBit z .hd s.val
  have e : ps = hdPorts z c u := by
    dsimp only [c]
    rw [Row.hd_column]
    exact hd_ports z (he (params z) x) (hd (params z) x s) s.val (endWires (params z) (hints (params z) x))
  have h := hint_fields z c u
  change entry ps = _
  rw [e,entry,h.1,h.2,word_bits,word_bits,value_bits_lt _ _ (word_lt ..),
    value_bits_lt _ _ (word_lt ..),low_word,low_word]
  rfl

private def fields {p : Params} {P : Nat} (x : Token p P) :=
  (x.val.val,x.ordinal.val,x.channel.val,x.kind.val,x.pos.val)

private theorem pair_fields (p : Params) {P} (i : Fin P) (k : Fin 4) (r y : Nat)
    (hr : r < 512) (hy : y < 2^23) :
    fields (pairToken p i k r y) = (y,r,0,k.val,i.val) := by
  change y < 8388608 at hy
  simp [fields,pairToken,Fin.ofNat,hr,hy]

private theorem emit_bits {d} (g : Stack (2^d)) (i : Fin (2^d)) (t : Tree) (v : Nat) :
    let r := rowTable t
    let c := column z (position g i) r v
    let u := publicBit z r v
    (Reduction.Sets.rowToken (params z) g t i v).map fields =
      if mask z r v && enabled z t c u then
        some (publicLow t v + bitValue (byteAt z t c) (byteWidth t),
          publicRank t v + bitValue (rankAt z t c u) (rankBits t),stream t v,kind t,i.val)
      else none := by
  dsimp only
  let x := position g i
  let p := params z
  have eq : 512*(v/512)+v%512 = v := by omega
  have xa' : xa p x (v/512) (v%512) = column z x .xa v := by
    delta xa
    rw [eq]
    cases z <;> rfl
  have sc' : sc p x v = column z x .sc v := by cases z <;> rfl
  have sj' : sj p x v = column z x .sj v := by cases z <;> rfl
  have ah' : ah p x (address (v/256) (v%256)) = column z x .ah v := by
    rw [show address (v/256) (v%256) = v by delta address; omega]
    cases z <;> rfl
  have rd' : rd p x (256*(v/256)+v%256) = column z x .rd v := by
    rw [show 256*(v/256)+v%256 = v by omega]
    cases z <;> rfl
  dsimp only [p,x] at xa' sc' ah' sj' rd'
  delta Reduction.Sets.rowToken
  rw [live_mask]
  by_cases on : mask z (rowTable t) v = true
  case neg => simp [on]
  rw [ite_eq_left on,on,Bool.true_and]
  cases t <;> simp only [rowTable,mask,Bool.and_eq_true,decide_eq_true_eq] at on
  · rw [Reduction.Sets.parse,dite_eq_left on,Option.bind_some,Reduction.Sets.portToken]
    have em (c : Nat → Bool) : port "em" ((MatrixAccept c).read c 32).2 = [enabled z .xa c (publicBit z .xa v)] := by kernel_rfl
    simp only [matrixOn,xa',em,List.cons.injEq,and_true,rowTable,publicLow,publicRank,stream,kind,
      byteAt,byteWidth,rankAt,rankBits,ite_eq_right (by decide : (.xa : Tree) ≠ .rd),Nat.zero_add]
    rw [apply_ite (Option.map fields)]
    delta source
    simp only [Option.map_some,Option.map_none,fields,ordinal,low_word]
    rfl
  · rw [Reduction.Sets.parse,dite_eq_left on,Option.bind_some,Reduction.Sets.portToken,Reduction.Sets.tokenAt]
    have eff (c : Nat → Bool) : port "eff" ((challenge (params z) c).read c 14).2 = [enabled z .sc c (publicBit z .sc v)] := by cases z <;> kernel_rfl
    delta sampleByte
    simp only [ballOn,Bridge.Sets.rank,sc',eff,List.cons.injEq,and_true,rowTable,publicLow,
      publicRank,stream,kind,byteAt,byteWidth,rankAt,rankBits,ite_eq_right (by decide : (.sc : Tree) ≠ .rd),Nat.zero_add]
    split
    · rw [Option.map_some,pair_fields _ _ _ _ _ ((word_lt ..).trans (by decide)) ((word_lt ..).trans (by decide)),low_word]
      rfl
    · rfl
  · have h : v < 128 := on.trans_le (by cases z <;> decide)
    rw [Reduction.Sets.parse,dite_eq_left h,Option.bind_some,Reduction.Sets.portToken]
    dsimp only
    rw [hd_read z (position g i) ⟨v,h⟩]
    simp only [rowTable,publicLow,publicRank,stream,kind,byteWidth,rankBits,ite_eq_right (by decide : (.hd : Tree) ≠ .rd),Nat.zero_add]
    split
    · rw [Option.map_some,Option.map_some,pair_fields _ _ _ _ _ ((bitValue_lt ..).trans (by decide)) ((bitValue_lt ..).trans (by decide))]
      rfl
    · rfl
  · have h : v/256 < p.k*p.l := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr on
    rw [Reduction.Sets.parse,dite_eq_left h,Option.bind_some,Reduction.Sets.portToken,Reduction.Sets.tokenAt]
    delta Bridge.Sets.target
    simp only [Option.map_some,fields,ah',low_word,rowTable,enabled,ite_true,
      publicLow,publicRank,stream,kind,byteAt,byteWidth,rankBits,ite_eq_right (by decide : (.ah : Tree) ≠ .rd),Nat.zero_add]
    rfl
  · have h : v < 512 := on.trans_le (by cases z <;> decide)
    rw [Reduction.Sets.parse,dite_eq_left on,Option.bind_some,Reduction.Sets.portToken,Reduction.Sets.tokenAt,
      Option.map_some,pair_fields _ _ _ _ _ h ((Fin.isLt _).trans (by decide))]
    delta Rows.Parametric.index
    simp only [sj',low_word,rowTable,enabled,ite_true,publicLow,publicRank,
      stream,kind,byteAt,byteWidth,rankBits,ite_eq_right (by decide : (.sj : Tree) ≠ .rd),Nat.zero_add]
    rfl
  · have h : v/256 < p.k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr on
    rw [Reduction.Sets.parse,dite_eq_left h,Option.bind_some,Reduction.Sets.portToken,Reduction.Sets.tokenAt]
    dsimp only
    rw [rd']
    simp only [rowTable,enabled,publicLow,publicRank,stream,kind,byteWidth,rankBits,ite_true]
    split
    · rw [Option.map_some,pair_fields _ _ _ _ _ (h.trans_le (by cases z <;> decide)) (by dsimp; omega)]
      rfl
    · rfl

private def fieldValue (β : E) (a : Nat × Nat × Nat × Nat × Nat) :=
  β + (eOfNat a.1 + eOfNat (2^23*a.2.1) + eOfNat (2^32*a.2.2.1) +
    eOfNat (2^kindShift (params z)*a.2.2.2.1) + eOfNat (2^40*a.2.2.2.2))

private theorem factor_fields {P} (β : E) (x : Option (Token (params z) P)) :
    ProductTreeStep.Physical.factor Verifier.pinE_embed β (x.map Bridge.Sets.encode) =
      (x.map fields).elim 1 (fieldValue z β) := by
  cases x with
  | none => rfl
  | some y => exact congrArg (β + ·) (packed_encode (params z) (params_wide z) y)

/-- Each Boolean leaf evaluates the token at the actual physical ports, including masked rows. -/
theorem vertex_factor {d} (β : E) (cs : List Verifier.PointClaim) (g : Stack (2^d))
    (b : TerminalDraw.Bits (dim z d)) (t : Tree) :
    let r := rowTable t
    vertexBody z (rowPrior z β cs) g b (.leaf r) =
      ProductTreeStep.Physical.factor Verifier.pinE_embed β
        ((Reduction.Sets.rowToken (params z) g t (posIndex z b) (localRow z r b)).map Bridge.Sets.encode) := by
  dsimp only
  let r := rowTable t
  let v := localRow z r b
  let i := posIndex z b
  let c := column z (position g i) r v
  let u := publicBit z r v
  let bv := bitValue (byteAt z t c) (byteWidth t)
  let rv := bitValue (rankAt z t c u) (rankBits t)
  have hv : v < 2^rho z r := (TerminalDraw.address (rho z r) (b ∘ low z r)).isLt
  have zero : eOfNat 0 = 0 := rfl
  have ev : eOfNat (publicLow t v + bv) = eOfNat (publicLow t v) + eOfNat bv := by
    cases t <;> simp [publicLow,bv,byteWidth,show ∀ f, bitValue f 0 = 0 from fun _ => rfl,zero]
  have er : eOfNat (2^23 * (publicRank t v + rv)) = eOfNat (2^23*publicRank t v) + eOfNat (2^23*rv) := by
    cases t <;> simp [publicRank,rv,rankBits,show ∀ f, bitValue f 0 = 0 from fun _ => rfl,zero]
  rw [vertex_leaf,factor_fields,emit_bits]
  change 1 + FixedProjection.bitE (mask z r v) * FixedProjection.bitE (enabled z t c u) *
    (1 + (β + eOfNat (tagWord z r v) + eOfNat (2^40*i.val)) + (eOfNat bv + eOfNat (2^23*rv))) =
    (if mask z r v && enabled z t c u then _ else none).elim 1 (fieldValue z β)
  cases hm : mask z r v <;> cases hg : enabled z t c u <;>
    simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,FixedProjection.bitE_false,
      FixedProjection.bitE_true,zero_mul,one_mul,mul_zero,add_zero,Option.elim_none,Option.elim_some]
  rw [fieldValue,ev,er,tag_value z t v hv]
  linear_combination (norm := ring) (CharTwo.add_self_eq_zero (1 : E))


end
end MldsaGkr.Proof.Protocol.Physical
