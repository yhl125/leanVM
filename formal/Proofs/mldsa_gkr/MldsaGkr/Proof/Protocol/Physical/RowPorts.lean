import MldsaGkr.Proof.Protocol.Physical.Product
import MldsaGkr.Proof.Protocol.Emit
import MldsaGkr.Proof.Protocol.Physical.Packed
import MldsaGkr.Proof.Protocol.Physical.RowTarget
import MldsaGkr.Proof.Protocol.Physical.RowBounds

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
set_option maxHeartbeats 5000000
variable (z : Variant)
def hdPorts (c u : Nat → Bool) :=
  ((template (params z) .hd c u).read c (primary (params z) .hd)).2

def enabled (t : Tree) (c u : Nat → Bool) :=
  match t with
  | .xa => (port "em" ((MatrixAccept c).read c 32).2).headD false
  | .sc => (port "eff" ((challenge (params z) c).read c 14).2).headD false
  | .hd => (port "active" (hdPorts z c u)).headD false
  | .rd => c 23 | _ => true

def byteAt (t : Tree) (c : Nat → Bool) : Nat → Bool :=
  match t with | .hd => fun j => c (8*(params z).k+j) | _ => c
def byteWidth : Tree → Nat
  | .xa | .ah => 23 | .sc | .hd | .sj => 8 | .rd => 0
def rankAt (t : Tree) (c u : Nat → Bool) : Nat → Bool :=
  match t with | .xa => fun j => c (23+j) | .sc => fun j => c (8+j)
               | .hd => fun j => (port "poly" (hdPorts z c u)).getD j false
               | _ => fun _ => false
def rankBits : Tree → Nat | .xa => 8 | .sc => 6 | .hd => 3 | _ => 0

def chunk (shift width : Nat) (f : Nat → Bool) :=
  (List.range width).map (fun j => (shift+j, f j))

private theorem row_gate (t : Tree) (c u : Nat → Bool) :
    (gate z (rowTable t)).bit c u = enabled z t c u := by
  cases z <;> cases t <;> kernel_rfl

private theorem row_parts (t : Tree) (c u : Nat → Bool) :
    ((privateParts z (rowTable t)).map fun q => (q.1,q.2.bit c u)) =
      chunk 0 (byteWidth t) (byteAt z t c) ++ chunk 23 (rankBits t) (rankAt z t c u) := by
  cases z <;> cases t <;> kernel_rfl

private theorem sum_chunk (s w : Nat) (f : Nat → Bool) :
    ((chunk s w f).map (fun q => eOfNat (2^q.1) * FixedProjection.bitE q.2)).sum =
      eOfNat (2^s * bitValue f w) := by
  rw [packed_bits]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simp [chunk,List.map_map,Function.comp_def]

private theorem private_value (t : Tree) (c u : Nat → Bool) :
    (∑ j : Fin (privateParts z (rowTable t)).length,
      let q := (privateParts z (rowTable t))[j]
      eOfNat (2^q.1) * FixedProjection.bitE (q.2.bit c u)) =
    eOfNat (bitValue (byteAt z t c) (byteWidth t)) + eOfNat (2^23 * bitValue (rankAt z t c u) (rankBits t)) := by
  let ev := fun (q : Nat × Bool) => eOfNat (2^q.1) * FixedProjection.bitE q.2
  have he := congrArg (fun xs => (xs.map ev).sum) (row_parts z t c u)
  simp only [List.map_append,List.sum_append] at he
  rw [←List.sum_ofFn]
  have eq : (List.ofFn fun j : Fin (privateParts z (rowTable t)).length =>
       eOfNat (2^((privateParts z (rowTable t))[j]).1) * FixedProjection.bitE (((privateParts z (rowTable t))[j]).2.bit c u)) =
       (((privateParts z (rowTable t)).map (fun q => (q.1,q.2.bit c u))).map ev) := by
    apply List.ext_getElem <;> simp [ev]
  rw [eq,he,sum_chunk,sum_chunk,pow_zero,one_mul]

private theorem pointPos {p} (b : TerminalDraw.Bits (dim z p)) :
    (∑ j : Fin p, if b (j.natAdd (layout z).rowLog) then eOfNat (2^(40+j.val)) else 0) =
      eOfNat (2^40*(posIndex z b).val) := by
  let i := posIndex z b
  have addr (j : Fin p) : i.val.testBit j.val = b (j.natAdd (layout z).rowLog) := by
    exact (GadgetLayer.slot_bits (k := p) i j).symm.trans (congrFun
      ((TerminalDraw.address p).symm_apply_apply (fun j => b (j.natAdd (layout z).rowLog))) j)
  have e := packed_bits i.val.testBit p 40
  rw [bitValue_of_testBit _ _ i.isLt,←Fin.sum_univ_eq_sum_range] at e
  rw [e]
  apply sum_congr rfl
  intro j _
  rw [addr]
  cases b (j.natAdd (layout z).rowLog) <;> simp

theorem vertex_leaf {p} (β : E) (cs : List Verifier.PointClaim) (g : Stack (2^p))
    (b : TerminalDraw.Bits (dim z p)) (t : Tree) :
    let r := rowTable t
    let v := localRow z r b
    let i := posIndex z b
    let c := column z (position g i) r v
    let u := publicBit z r v
    vertexBody z (rowPrior z β cs) g b (.leaf r) =
      1 + FixedProjection.bitE (mask z r v) * FixedProjection.bitE (enabled z t c (publicBit z r v)) *
      (1 + (β + eOfNat (tagWord z r v) + eOfNat (2^40*i.val)) +
        (eOfNat (bitValue (byteAt z t c) (byteWidth t)) +
         eOfNat (2^23 * bitValue (rankAt z t c u) (rankBits t)))) := by
  dsimp only
  let r := rowTable t
  let pr := rowPrior z (p := p) β cs
  let c := column z (position g (posIndex z b)) r (localRow z r b)
  let u := publicBit z r (localRow z r b)
  have wire (w : Wire) (hw : inRange z r w = true) :
      w.form.value (fun k => MvPolynomial.eval (Sumcheck.vertex b) (committed z pr g r (.wire k))) =
      FixedProjection.bitE (w.bit c u) := by
    have atWire (k : Nat ⊕ Nat) : MvPolynomial.eval (Sumcheck.vertex b) (committed z pr g r (.wire k)) =
        FixedProjection.bitE (bitInput z g b r k) := by
      unfold committed
      rw [Sumcheck.interpolate_at]
      cases k <;> rfl
    simp_rw [atWire]
    rw [bitInput, Wire.value_bit]
    exact congrArg FixedProjection.bitE (read_columns z w r hw _ _ u (fun k hk => by simp [c,hk]))
  obtain ⟨hg,parts⟩ := Bool.and_eq_true_iff.mp (leaf_inputs_in_range z r)
  have val := private_value z t c u
  unfold vertexBody Row.body
  change 1 + MvPolynomial.eval (Sumcheck.vertex b) (committed z pr g r .mask) *
    (gate z r).form.value _ * _ = _
  rw [wire (gate z r) hg,row_gate]
  have pu (k : Tap) (non : ∀ a, k ≠ .wire (.inl a)) :
      MvPolynomial.eval (Sumcheck.vertex b) (committed z pr g r k) = publicAt z pr b r k := by
    cases k with
    | mask | tag => simp [committed,Sumcheck.interpolate_at]
    | wire a => cases a with
      | inr j => simp [committed,Sumcheck.interpolate_at]
      | inl j => exact (non j rfl).elim
  rw [pu .mask (by simp)]
  have tag : MvPolynomial.eval (Sumcheck.vertex b) (committed z (rowPrior z β cs) g (rowTable t) .tag) =
      β + eOfNat (tagWord z r (localRow z r b)) + eOfNat (2^40*(posIndex z b).val) :=
    (pu .tag (by simp)).trans (congrArg (_ + ·) (pointPos z b))
  have inner : (∑ j : Fin (privateParts z r).length,
       let q := (privateParts z r)[j]
       basisImage z pr q.1 * q.2.form.value (fun k => MvPolynomial.eval (Sumcheck.vertex b)
         (committed z pr g r (.wire k)))) = _ := (Eq.trans (b := ∑ j : Fin (privateParts z r).length,
           let q := (privateParts z r)[j]; eOfNat (2^q.1) * FixedProjection.bitE (q.2.bit c u)) (by
    apply sum_congr rfl
    intro j _
    exact congrArg (_ * ·) (wire _ (List.all_eq_true.mp parts _ (List.getElem_mem ..)))) val)
  dsimp only
  rw [tag]
  exact congrArg (fun v => 1 + FixedProjection.bitE (mask z r (localRow z r b)) * FixedProjection.bitE (enabled z t c u) *
    (1 + (β + eOfNat (tagWord z r (localRow z r b)) + eOfNat (2^40*(posIndex z b).val)) + v)) inner

def publicLow (t : Tree) (v : Nat) := if t = .rd then v%256 else 0
def publicRank (t : Tree) (v : Nat) := match t with
  | .rd => v/256 | .ah => v%256 | .sj => v | _ => 0
def stream (t : Tree) (v : Nat) := match t with
  | .xa => v/512 | .ah => v/256 | _ => 0
def kind : Tree → Nat | .xa | .ah => 1 | .sc | .sj => 2 | .hd | .rd => 3

theorem params_wide : Wide (params z) := by cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem tag_value (t : Tree) (v : Nat) (hv : v < 2^rho z (rowTable t)) :
    eOfNat (tagWord z (rowTable t) v) =
    eOfNat (publicLow t v) + eOfNat (2^23 * publicRank t v) + eOfNat (2^32 * stream t v) +
      eOfNat (2^kindShift (params z) * kind t) := by
  have hv' : publicLow t v < 2^23 := by cases t <;> simp [publicLow]; lia
  have hr : publicRank t v < 512 := by
    cases t <;> simp [publicRank] <;> first | omega | (cases z <;> change v < 64 at hv <;> omega) | (cases z <;> change v < 2048 at hv <;> omega)
  have hs : stream t v < 2^(kindShift (params z)-32) := by
    cases z <;> cases t <;> simp only [stream] <;>
      first
      | decide
      | (change v < 16384 at hv; change _ < 32; omega)
      | (change v < 8192 at hv; change _ < 32; omega)
      | (change v < 32768 at hv; change _ < 64; omega)
      | (change v < 16384 at hv; change _ < 64; omega)
  have e : tagWord z (rowTable t) v =
      publicLow t v + 2^23*publicRank t v + 2^32*stream t v + 2^kindShift (params z)*kind t := by
    have h : Verifier.Sets.Data.kindShift z = kindShift (params z) := by cases z <;> rfl
    cases t <;> simp only [rowTable,tagWord,publicLow,publicRank,stream,kind,h] <;>
      simp <;> ring
  have b : publicLow t v + 2^23*publicRank t v + 2^32*stream t v < 2^kindShift (params z) := by
    cases z
    · change _ < 2^37; change stream t v < 32 at hs; omega
    · change _ < 2^38; change stream t v < 64 at hs; omega
  rw [e,packed_add b,packed_add (k := 32) (by omega),packed_add hv']

theorem live_mask (t : Tree) (v : Nat) :
    inside (Reduction.Sets.mask (params z) t) v = mask z (rowTable t) v := by
  have mv := mask_values (params z) (params_wide z) v
  simp only [masks,List.map_cons,List.map_nil,List.cons.injEq] at mv
  obtain ⟨a,b,c,d,e,f,_⟩ := mv
  cases t <;> simp only [Reduction.Sets.mask,rowTable,mask,a,b,c,d,e,f,live] <;> simp [Nat.mul_comm 256]

theorem low_word (c : Nat → Bool) (w : Nat) :
    word c 0 w = bitValue c w := by simp [word]

theorem ordinal (c : Nat → Bool) :
    word c 23 9 % 256 = word c 23 8 := by
  have h : word c 23 8 < 256 := word_lt ..
  change (word c 23 8 + (if c (23+8) then 2^8 else 0)) % 256 = _
  split <;> omega

theorem hint_fields (c u : Nat → Bool) :
    port "poly" (hdPorts z c u) = wires (rankAt z .hd c u) 0 3 ∧
      port "y" (hdPorts z c u) = wires (byteAt z .hd c) 0 8 := by
  cases z <;> constructor <;> kernel_rfl

end
end MldsaGkr.Proof.Protocol.Physical
