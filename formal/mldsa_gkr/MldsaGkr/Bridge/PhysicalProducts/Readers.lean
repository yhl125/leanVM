import MldsaGkr.Bridge.PhysicalProducts.HintPorts

namespace MldsaGkr.Bridge.PhysicalProducts
open Records MatrixBinding MLDSA.Lemmas.ZEncoding MldsaGkr.Rows MldsaGkr.Lattice

private theorem fin_range (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem blocks {α} (n m : Nat) (f : Nat → Option α) :
    (List.range (n*m)).filterMap f = (List.finRange n).flatMap fun k =>
      (List.range m).filterMap fun j => f (m*k.val+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.filterMap_append, ih, List.finRange_succ_last,
      List.flatMap_append, List.flatMap_map, List.filterMap_map]
    simp [Nat.mul_comm n m]

private theorem matrix_blocks {α} (m : Nat) (f : Nat → Option α) :
    (List.range (4*(4*m))).filterMap f = (List.finRange 4).flatMap fun r =>
      (List.finRange 4).flatMap fun j =>
        (List.range m).filterMap fun u => f (m*MatrixRows.stream r j+u) := by
  rw [blocks]
  congr 1
  funext r
  rw [blocks]
  congr 1
  funext j
  congr 1
  funext u
  unfold MatrixRows.stream
  congr 1
  simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]

variable {p : Nat} (g : Stack (2^p)) (i : Fin (2^p))

/-- Keep each multiplicity while reading the natural representative of its K word. -/
def rowWords (t : Table) :=
  (List.range t.size).filterMap fun u => (emit g i t u).map BitVec.toNat

private theorem stream_bound (r j : Fin 4) : MatrixRows.stream r j < 16 := by
  unfold MatrixRows.stream
  lia

private theorem bits_lt (c : Nat → Bool) (w : Nat) {n : Nat} (h : 2^w ≤ n) :
    bitValue c w < n := Nat.lt_of_lt_of_le (bitValue_lt c w) h

private theorem low_ord (c : Nat → Bool) :
    MatrixRows.ord c % 256 = bitValue (fun b => c (23+b)) 8 := by
  have := bitValue_lt (fun b => c (23+b)) 8
  unfold MatrixRows.ord
  rw [bitValue]
  split <;> lia

theorem xa_rows (cap : 2^p ≤ 2^24) :
    rowWords g i .xa = (List.finRange 4).flatMap fun r =>
      (List.finRange 4).flatMap fun j => MatrixRows.xaLeaves g i r j := by
  unfold rowWords
  rw [show Table.xa.size = 4*(4*512) from rfl, matrix_blocks]
  apply congrArg (List.flatMap · (List.finRange 4))
  funext r
  apply congrArg (List.flatMap · (List.finRange 4))
  funext j
  unfold MatrixRows.xaLeaves
  apply List.filterMap_congr
  intro u hu
  have hu := List.mem_range.mp hu
  let s := MatrixRows.stream r j
  let c := MatrixRows.xaCol g i r j u
  have addr : xaBit g i (512*s+u) = c := by
    funext b
    simp only [xaBit, c, MatrixRows.xaCol, s, Nat.add_assoc]
  have enc := encode_nat i cap (bitValue_lt c 23)
    (bits_lt (fun b => c (23+b)) 8 (by decide)) (stream_bound r j) (by decide : 1 < 16)
  change ((emit g i .xa (512*s+u)).map _) = (if u < 336 ∧ c 55 then
    some (MatrixRows.packed i r j (MatrixRows.ord c % 256) (MatrixRows.val c)) else none)
  simp only [emit, Table.mask, decide_eq_true_eq, addr,
    show (512*s+u)%512 = u by lia, show (512*s+u)/512 = s by lia]
  by_cases mask : u < 336 <;> cases gate : c 55 <;>
    simp [mask, enc, MatrixRows.packed, MatrixRows.val, low_ord, s]

theorem ah_rows (cap : 2^p ≤ 2^24) :
    rowWords g i .ah = (List.finRange 4).flatMap fun r =>
      (List.finRange 4).flatMap fun j => MatrixRows.ahLeaves g i r j := by
  unfold rowWords
  rw [show Table.ah.size = 4*(4*256) from rfl, matrix_blocks]
  apply congrArg (List.flatMap · (List.finRange 4))
  funext r
  apply congrArg (List.flatMap · (List.finRange 4))
  funext j
  rw [← fin_range 256, List.filterMap_map]
  unfold MatrixRows.ahLeaves
  rw [← List.filterMap_eq_map']
  congr 1
  funext f
  have addr : 256*MatrixRows.stream r j+f.val = (matrixAddr r j f).val := Nat.add_comm _ _
  simp only [Function.comp_def, emit, Table.mask, ite_true, Option.map_some,
    show (256*MatrixRows.stream r j+f.val)%256 = f.val by lia,
    show (256*MatrixRows.stream r j+f.val)/256 = MatrixRows.stream r j by lia]
  rw [addr]
  rw [encode_nat i cap (bitValue_lt _ _) (by lia) (stream_bound r j) (by decide)]
  simp [MatrixRows.packed]
  rfl

theorem sc_rows (cap : 2^p ≤ 2^24) :
    rowWords g i .sc = BallChoices.scLeaves (wordView g) i := by
  unfold rowWords BallChoices.scLeaves
  congr 1
  funext u
  let c := BallChoices.scCol (wordView g) i u
  change ((emit g i .sc u).map _) = (if u < 264 ∧ c 34 then
    some (BallChoices.packed i (BallChoices.counter c) (BallChoices.indexByte c)) else none)
  have enc := encode_nat i cap (bits_lt c 8 (by decide)) (bits_lt (fun b => c (8+b)) 6 (by decide))
    (by decide : 0 < 16) (by decide : 2 < 16)
  by_cases mask : u < 264 <;> cases gate : c 34 <;>
    simp [emit, Table.mask, mask, ← show c = BallChoices.scCol (wordView g) i u from rfl,
      gate, enc, BallChoices.counter, BallChoices.indexByte, BallChoices.packed]

theorem sj_rows (cap : 2^p ≤ 2^24) :
    rowWords g i .sj = BallChoices.sjLeaves (wordView g) i := by
  unfold rowWords BallChoices.sjLeaves
  rw [show Table.sj.size = 39+25 from rfl, List.range_add, List.filterMap_append]
  have tail : ((List.range 25).map (39+·)).filterMap
      (fun u => (emit g i .sj u).map BitVec.toNat) = [] := by
    rw [List.filterMap_map, List.filterMap_eq_nil_iff]
    intro u _
    simp [emit, Table.mask]
  rw [tail, List.append_nil, ← fin_range 39, List.filterMap_map, ← List.filterMap_eq_map']
  congr 1
  funext t
  have hv := bitValue_lt (BallChoices.sjCol (wordView g) i t.val) 8
  simp only [Function.comp_def, emit, Table.mask, decide_eq_true_eq, t.isLt, ite_true, Option.map_some]
  rw [encode_nat i cap (by unfold BallChoices.sjIndex; lia) (by lia) (by decide) (by decide)]
  simp [BallChoices.packed]

theorem hd_rows (cap : 2^p ≤ 2^24) :
    rowWords g i .hd = CommittedHint.hdWords g i := by
  unfold rowWords CommittedHint.hdWords HintProduct.hdCells
  rw [show Table.hd.size = 128 from rfl, ← fin_range 128, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext u
  let c := CommittedHint.hdCol g i u
  have ⟨act, poly, y⟩ := hd_ports c (CommittedHint.slotPublic u)
  change (port "active" (CommittedHint.ports g i u)).headD false = parity c 72 8 false at act
  change port "poly" (CommittedHint.ports g i u) = _ at poly
  change port "y" (CommittedHint.ports g i u) = _ at y
  have rank : value (port "poly" (CommittedHint.ports g i u)) = hdPoly c := by
    simp [poly, value, hdPoly]
  have byte : value (port "y" (CommittedHint.ports g i u)) = bitValue (fun b => c (32+b)) 8 := by
    rw [y, MatrixRows.wireBits, value_bits_lt _ _ (bitValue_lt _ _)]
  have pos : i.val < 16777216 := Nat.lt_of_lt_of_le i.isLt cap
  have bounds : value (port "poly" (CommittedHint.ports g i u)) < MLDSA.Spec.k ∧
      value (port "y" (CommittedHint.ports g i u)) < MLDSA.Spec.n :=
    CommittedHint.portBounds c (CommittedHint.slotPublic u)
  rw [rank, byte] at bounds
  obtain ⟨poly_lt, byte_lt⟩ := bounds
  have enc := encode_nat i cap (Nat.lt_trans byte_lt (by decide))
    (Nat.lt_trans poly_lt (by decide)) (by decide : 0 < 16) (by decide : 3 < 16)
  simp only [CommittedHint.tag, Hints.entry, act, rank, byte]
  by_cases mask : u.val < 80 <;> cases gate : parity c 72 8 false <;>
    simp [emit, Table.mask, show hdBit g i u.val = c from rfl, mask,
      gate, enc, HintProduct.hdCell, poly_lt, byte_lt, HintProduct.word, Nat.mod_eq_of_lt pos]

theorem rd_rows (cap : 2^p ≤ 2^24) :
    rowWords g i .rd = CommittedHint.rdWords g i := by
  unfold rowWords CommittedHint.rdWords HintProduct.rdCells
  rw [show Table.rd.size = 4*256 from rfl, blocks, List.map_flatMap]
  congr 1
  funext r
  rw [← fin_range 256, List.filterMap_map, List.map_filterMap]
  congr 1
  funext j
  let a := rowAddr r j
  have addr : 256*r.val+j.val = a.val := Nat.add_comm _ _
  have pos : i.val < 16777216 := Nat.lt_of_lt_of_le i.isLt cap
  have lo : a.val%256 = j.val := by simp [a, rowAddr, Nat.mod_eq_of_lt j.isLt]
  have hi : a.val/256 = r.val := by dsimp [a, rowAddr]; lia
  have bit : (StageZero.rdRow g i a).getLsbD 23 = MatrixRows.plane g i (1447936+1024*23+a.val) := by
    have hw : (1447936 + 1024*23 + a.val)/64 < 65536 := by have := a.isLt; lia
    rw [StageZero.rdRow_bit _ _ _ _ (by decide)]
    simp [StageZero.planeBit, MatrixRows.plane, MatrixRows.localWord, hw]
  have enc := encode_nat i cap (v := j.val) (r := r.val) (by lia) (by lia)
    (by decide : 0 < 16) (by decide : 3 < 16)
  change ((emit g i .rd (256*r.val+j.val)).map _) =
    (if (StageZero.rdRow g i a).getLsbD 23 then some (r,j) else none).map (HintProduct.word i)
  rw [addr, bit]
  cases gate : MatrixRows.plane g i (1447936+1024*23+a.val) <;>
    simp [emit, Table.mask, gate, lo, hi, enc, Option.map, HintProduct.word, Nat.mod_eq_of_lt pos]

end MldsaGkr.Bridge.PhysicalProducts
