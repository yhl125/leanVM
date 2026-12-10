import MldsaGkr.Proof.Protocol.GadgetInitial
import MldsaGkr.Proof.Protocol.Packed
import MldsaGkr.Proof.Protocol.RowTarget
import MldsaGkr.Bridge.ConstraintWiring.Records
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction RowConstraints ProductDescent
open MldsaGkr.Bridge Records PhysicalProducts ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open MLDSA.Lemmas.ZEncoding
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def enabled (t : Tree) (c : Nat → Bool) :=
  match t with
  | .xa => c 55 | .sc => c 34 | .hd => parity c 72 8 false | .rd => c 23 | _ => true

private def byteAt (t : Tree) (c : Nat → Bool) : Nat → Bool :=
  match t with | .hd => fun j => c (32+j) | _ => c
private def byteWidth : Tree → Nat
  | .xa | .ah => 23 | .sc | .hd | .sj => 8 | .rd => 0
private def rankAt (t : Tree) (c : Nat → Bool) : Nat → Bool :=
  match t with | .xa => fun j => c (23+j) | .sc => fun j => c (8+j)
               | .hd => fun j => if j = 0 then parity c 48 24 true else parity c 56 8 true
               | _ => fun _ => false
private def rankWidth : Tree → Nat | .xa => 8 | .sc => 6 | .hd => 2 | _ => 0

private def chunk (shift width : Nat) (f : Nat → Bool) :=
  (List.range width).map (fun j => (shift+j, f j))

private theorem row_gate (t : Tree) (c u : Nat → Bool) :
    (gate (rowTable t)).bit c u = enabled t c := by
  cases t <;> try rfl
  exact (show (gate (rowTable .hd)).bit c u =
    (MldsaGkr.Rows.port "active" ((MldsaGkr.Rows.HintDecode c u).read c 48).2).headD false by rfl).trans (hd_ports c u).1

attribute [local cbv_opaque] Bool.and Bool.not Bool.beq

private theorem row_parts (t : Tree) (c u : Nat → Bool) :
    ((privateParts (rowTable t)).map fun q => (q.1,q.2.bit c u)) =
      chunk 0 (byteWidth t) (byteAt t c) ++ chunk 23 (rankWidth t) (rankAt t c) := by
  cases t with
  | xa | sc | sj | ah | rd => rfl
  | hd =>
    let ps := ((MldsaGkr.Rows.HintDecode c u).read c 48).2
    have hd : ((privateParts (rowTable .hd)).map fun q => (q.1,q.2.bit c u)) =
          chunk 0 8 (fun j => (MldsaGkr.Rows.port "y" ps).getD j false) ++
          chunk 23 2 (fun j => (MldsaGkr.Rows.port "poly" ps).getD j false) := by cbv
    rw [hd]
    have hp := (hd_ports c u).2
    change MldsaGkr.Rows.port "poly" ps = _ ∧ MldsaGkr.Rows.port "y" ps = _ at hp
    rw [hp.1,hp.2]
    rfl

private theorem sum_chunk (s w : Nat) (f : Nat → Bool) :
    ((chunk s w f).map (fun q => eOfNat (2^q.1) * FixedProjection.bitE q.2)).sum =
      eOfNat (2^s * bitValue f w) := by
  rw [packed_bits]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simp [chunk,List.map_map,Function.comp_def]

private theorem private_value (t : Tree) (c u : Nat → Bool) :
    (∑ j : Fin (privateParts (rowTable t)).length,
      let q := (privateParts (rowTable t))[j]
      eOfNat (2^q.1) * FixedProjection.bitE (q.2.bit c u)) =
    eOfNat (bitValue (byteAt t c) (byteWidth t)) + eOfNat (2^23 * bitValue (rankAt t c) (rankWidth t)) := by
  let ev := fun (q : Nat × Bool) => eOfNat (2^q.1) * FixedProjection.bitE q.2
  have he := congrArg (fun xs => (xs.map ev).sum) (row_parts t c u)
  simp only [List.map_append,List.sum_append] at he
  rw [←List.sum_ofFn]
  have eq : (List.ofFn fun j : Fin (privateParts (rowTable t)).length =>
       eOfNat (2^((privateParts (rowTable t))[j]).1) * FixedProjection.bitE (((privateParts (rowTable t))[j]).2.bit c u)) =
       (((privateParts (rowTable t)).map (fun q => (q.1,q.2.bit c u))).map ev) := by
    apply List.ext_getElem <;> simp [ev]
  rw [eq,he,sum_chunk,sum_chunk,pow_zero,one_mul]

private theorem pointPos {p} (b : TerminalDraw.Bits (dim p)) :
    (∑ j : Fin p, if b (j.natAdd 14) then eOfNat (2^(40+j.val)) else 0) =
      eOfNat (2^40*(posIndex b).val) := by
  let i := posIndex b
  have addr (j : Fin p) : i.val.testBit j.val = b (j.natAdd 14) := by
    exact (GadgetLayer.slot_bits (k := p) i j).symm.trans (congrFun
      ((TerminalDraw.address p).symm_apply_apply (fun j => b (j.natAdd 14))) j)
  have e := packed_bits i.val.testBit p 40
  rw [bitValue_of_testBit _ _ i.isLt,←Fin.sum_univ_eq_sum_range] at e
  rw [e]
  apply sum_congr rfl
  intro j _
  rw [addr]
  cases b (j.natAdd 14) <;> simp

private theorem vertex_leaf {p} (β : E) (cs : List Verifier.PointClaim) (g : Stack (2^p))
    (b : TerminalDraw.Bits (dim p)) (t : Tree) :
    let r := rowTable t
    let v := localRow r b
    let i := posIndex b
    let c := column g i r v
    vertexBody (Protocol.rowPrior β cs) g b (.leaf r) =
      1 + FixedProjection.bitE (mask r v) * FixedProjection.bitE (enabled t c) *
      (1 + (β + eOfNat (tagWord r v) + eOfNat (2^40*i.val)) +
        (eOfNat (bitValue (byteAt t c) (byteWidth t)) +
         eOfNat (2^23 * bitValue (rankAt t c) (rankWidth t)))) := by
  dsimp only
  let r := rowTable t
  let pr := Protocol.rowPrior (p := p) β cs
  let c := column g (posIndex b) r (localRow r b)
  let u := publicBit r (localRow r b)
  have wire (w : Wire) (hw : w.inRange r = true) :
      w.form.value (fun k => MvPolynomial.eval (Sumcheck.vertex b) (committed pr g r (.wire k))) =
      FixedProjection.bitE (w.bit c u) := by
    have atWire (k : Nat ⊕ Nat) : MvPolynomial.eval (Sumcheck.vertex b) (committed pr g r (.wire k)) =
        FixedProjection.bitE (bitInput g b r k) := by
      unfold committed
      rw [Sumcheck.interpolate_at]
      cases k <;> rfl
    simp_rw [atWire]
    rw [bitInput, Wire.value_bit]
    exact congrArg FixedProjection.bitE (w.read_columns r hw _ _ u (fun k hk => by simp [c,hk]))
  obtain ⟨hg,parts⟩ := Bool.and_eq_true_iff.mp (leaf_inputs_in_range r)
  have val := private_value t c u
  unfold vertexBody body
  change 1 + MvPolynomial.eval (Sumcheck.vertex b) (committed pr g r .mask) *
    (gate r).form.value _ * _ = _
  rw [wire (gate r) hg,row_gate]
  have pu (k : Tap) (non : ∀ a, k ≠ .wire (.inl a)) :
      MvPolynomial.eval (Sumcheck.vertex b) (committed pr g r k) = publicAt pr b r k := by
    cases k with
    | mask | tag => simp [committed,Sumcheck.interpolate_at]
    | wire a => cases a with
      | inr j => simp [committed,Sumcheck.interpolate_at]
      | inl j => exact (non j rfl).elim
  rw [pu .mask (by simp)]
  have tag : MvPolynomial.eval (Sumcheck.vertex b) (committed (Protocol.rowPrior β cs) g (rowTable t) .tag) =
      β + eOfNat (tagWord r (localRow r b)) + eOfNat (2^40*(posIndex b).val) :=
    (pu .tag (by simp)).trans (congrArg (_ + ·) (pointPos b))
  have inner : (∑ j : Fin (privateParts r).length,
       let q := (privateParts r)[j]
       basisImage pr q.1 * q.2.form.value (fun k => MvPolynomial.eval (Sumcheck.vertex b)
         (committed pr g r (.wire k)))) = _ := (Eq.trans (b := ∑ j : Fin (privateParts r).length,
           let q := (privateParts r)[j]; eOfNat (2^q.1) * FixedProjection.bitE (q.2.bit c u)) (by
    apply sum_congr rfl
    intro j _
    exact congrArg (_ * ·) (wire _ (List.all_eq_true.mp (of_decide_eq_true parts) _ (List.getElem_mem ..)))) val)
  dsimp only
  rw [tag]
  exact congrArg (fun v => 1 + FixedProjection.bitE (mask r (localRow r b)) * FixedProjection.bitE (enabled t c) *
    (1 + (β + eOfNat (tagWord r (localRow r b)) + eOfNat (2^40*(posIndex b).val)) + v)) inner

private def publicLow (t : Tree) (v : Nat) := if t = .rd then v%256 else 0
private def publicRank (t : Tree) (v : Nat) := match t with
  | .rd => v/256 | .ah => v%256 | .sj => v | _ => 0
private def stream (t : Tree) (v : Nat) := match t with
  | .xa => v/512 | .ah => v/256 | _ => 0
private def kind : Tree → Nat | .xa | .ah => 1 | .sc | .sj => 2 | .hd | .rd => 3

private theorem tag_value (t : Tree) (v : Nat) (hv : v < t.size) :
    eOfNat (tagWord (rowTable t) v) =
    eOfNat (publicLow t v) + eOfNat (2^23 * publicRank t v) + eOfNat (2^32 * stream t v) +
      eOfNat (2^36 * kind t) := by
  have hv' : publicLow t v < 2^23 := by cases t <;> simp [publicLow]; lia
  have hr : publicRank t v < 512 := by cases t <;> simp_all [publicRank,PhysicalProducts.Table.size] <;> lia
  have hs : stream t v < 16 := by cases t <;> simp_all [stream,PhysicalProducts.Table.size] <;> lia
  have e : tagWord (rowTable t) v =
      publicLow t v + 2^23*publicRank t v + 2^32*stream t v + 2^36*kind t := by
    cases t <;> simp [rowTable,tagWord,publicLow,publicRank,stream,kind] <;> lia
  rw [e,packed_add (k := 36) (by lia),packed_add (k := 32) (by lia),packed_add hv']

private theorem emit_bits {p} (g : Stack (2^p)) (pos : Fin (2^p)) (t : Tree) (v : Nat) :
    let r := rowTable t
    let c := column g pos r v
    emit g pos t v = if mask r v && enabled t c then
      some (encode (publicLow t v + bitValue (byteAt t c) (byteWidth t))
        (publicRank t v + bitValue (rankAt t c) (rankWidth t)) (stream t v) (kind t) pos.val)
      else none := by
  have sc : BallChoices.scCol (MatrixBinding.wordView g) pos v = column g pos .sc v := by
    funext j
    exact raw_plane _ _ (by lia)
  have sj : BallChoices.sjCol (MatrixBinding.wordView g) pos v = column g pos .sj v := by
    funext j
    exact raw_plane _ _ (by lia)
  have hd : hdBit g pos v = column g pos .hd v := by
    funext j
    simp only [hdBit,column,columnOffset,ConstraintWiring.Table.base,ConstraintWiring.Table.height]
    split <;> rfl
  have hpoly (c : Nat → Bool) :
      bitValue (rankAt .hd c) 2 = hdPoly c := by
    unfold hdPoly
    cases e : parity c 48 24 true <;> cases f : parity c 56 8 true <;>
      simp [rankAt,bitValue,e,f]
  cases t <;>
    simp only [emit,PhysicalProducts.Table.mask,rowTable,mask,enabled,publicLow,publicRank,stream,
      kind,byteAt,byteWidth,rankWidth,sc,sj,BallChoices.sjIndex,hd,hpoly]
  all_goals simp [rankAt, show ∀ f, bitValue f 0 = 0 from fun _ => rfl]
  all_goals first | rfl | (split_ifs <;> simp_all [column,columnOffset,ConstraintWiring.Table.base,ConstraintWiring.Table.height,xaBit])
  rfl

/-- A Boolean entry of the constraint table's leaf polynomial is the product tree's emitted masked factor on the same stack. -/
theorem vertex_factor {p} (β : E) (cs : List Verifier.PointClaim) (g : Stack (2^p))
    (b : TerminalDraw.Bits (dim p)) (t : Tree) :
    let r := rowTable t
    vertexBody (Protocol.rowPrior β cs) g b (.leaf r) =
      ProductTreeStep.Physical.factor Verifier.pinE_embed β (emit g (posIndex b) t (localRow r b)) := by
  dsimp only
  let r := rowTable t
  let v := localRow r b
  let i := posIndex b
  let c := column g i r v
  let bv := bitValue (byteAt t c) (byteWidth t)
  let rv := bitValue (rankAt t c) (rankWidth t)
  have hv : v < t.size := by
    have bound := (TerminalDraw.address (rho r) (b ∘ low r)).isLt
    have dim : 2^(rho r) = t.size := by cases t <;> decide
    exact bound.trans_eq dim
  have lowBound : publicLow t v + bv < 2^23 := by
    have h := bitValue_lt (byteAt t c) (byteWidth t)
    cases t <;> simp_all [publicLow,byteWidth,bv,show ∀ f, bitValue f 0 = 0 from fun _ => rfl] <;> lia
  have rankBound : publicRank t v + rv < 512 := by
    have h := bitValue_lt (rankAt t c) (rankWidth t)
    cases t <;> simp_all [publicRank,rankWidth,rv,PhysicalProducts.Table.size,show ∀ f, bitValue f 0 = 0 from fun _ => rfl] <;> lia
  have hs : stream t v < 16 := by cases t <;> simp_all [stream,PhysicalProducts.Table.size] <;> lia
  have hk : kind t < 16 := by cases t <;> decide
  have zero : eOfNat 0 = 0 := rfl
  have ev : eOfNat (publicLow t v + bv) = eOfNat (publicLow t v) + eOfNat bv := by
    cases t <;> simp [publicLow,bv,byteWidth,show ∀ f, bitValue f 0 = 0 from fun _ => rfl,zero]
  have er : eOfNat (2^23 * (publicRank t v + rv)) = eOfNat (2^23*publicRank t v) + eOfNat (2^23*rv) := by
    cases t <;> simp [publicRank,rv,rankWidth,show ∀ f, bitValue f 0 = 0 from fun _ => rfl,zero]
  rw [vertex_leaf,emit_bits]
  change 1 + FixedProjection.bitE (mask r v) * FixedProjection.bitE (enabled t c) *
    (1 + (β + eOfNat (tagWord r v) + eOfNat (2^40*i.val)) + (eOfNat bv + eOfNat (2^23*rv))) =
    ProductTreeStep.Physical.factor _ β (if mask r v && enabled t c then _ else none)
  cases hm : mask r v <;> cases hg : enabled t c <;>
    simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,FixedProjection.bitE_false,
      FixedProjection.bitE_true,zero_mul,one_mul,mul_zero,add_zero,ProductTreeStep.Physical.factor,Option.elim_none,Option.elim_some]
  rw [packed_encode _ _ _ _ _ lowBound rankBound hs hk,ev,er,tag_value t v hv]
  linear_combination (norm := ring) (CharTwo.add_self_eq_zero (1 : E))

end
end MldsaGkr.Proof.Protocol

