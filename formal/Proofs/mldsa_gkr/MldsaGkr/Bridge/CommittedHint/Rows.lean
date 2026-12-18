import MldsaGkr.Bridge.HintProduct
import MldsaGkr.Bridge.MatrixRows.Rows

namespace MldsaGkr.Bridge.CommittedHint
open MldsaGkr.Rows MLDSA.Spec MLDSA.Lemmas.ZEncoding Records

variable {P : Nat} (g : Stack P) (i : Fin P)

def heCol (b : Nat) := MatrixRows.plane g i (2753600 + b)

def hdCol (s : Fin 128) (b : Nat) :=
  if b < 32 then heCol g i b else MatrixRows.plane g i (2742528 + 128*(b-32) + s.val)

def slotPublic (s : Fin 128) (b : Nat) :=
  if b < 8 then s.val.testBit b else decide (s.val ≠ 0)

def ports (s : Fin 128) :=
  let c := hdCol g i s
  ((HintDecode c (slotPublic s)).read c 48).2

def tag (s : Fin 128) := Hints.entry (ports g i s)

abbrev raw := (readField g i .sig).extract 2336 2420

/-- The byte arguments index aligned groups of eight little-endian RAW_SIG bits. -/
structure RowWiring : Prop where
  he : (HintEnds (heCol g i)).accepts (wires (heCol g i) 32 31) (fun _ => True)
  hd : ∀ s, let c := hdCol g i s
    (HintDecode c (slotPublic s)).accepts (wires c 48 65) (fun _ => True)
  hintEndpoint : ∀ (e : Fin 4) (b : Fin 8), heCol g i (8*e.val+b.val) =
    (sourceByte g i .sig ⟨2416+e.val, by change _ < 2420; lia⟩).toNat.testBit b
  hintIndex : ∀ (s : Fin 128) (_hs : s.val < 80) (b : Fin 8),
    hdCol g i s (32+b.val) =
      (sourceByte g i .sig ⟨2336+s.val, by change _ < 2420; lia⟩).toNat.testBit b ∧
    hdCol g i s (40+b.val) =
      if s.val = 0 then false else hdCol g i ⟨s.val-1, by lia⟩ (32+b.val)

private def byte (c : Nat → Bool) (a : Nat) := UInt8.ofNat (bitValue (fun b => c (a+b)) 8)

private theorem byte_nat (c : Nat → Bool) (a : Nat) :
    (byte c a).toNat = bitValue (fun b => c (a+b)) 8 :=
  UInt8.toNat_ofNat_of_lt' (bitValue_lt _ 8)

private theorem byte_eq (c : Nat → Bool) (a : Nat) (y : UInt8)
    (h : ∀ b : Fin 8, c (a+b.val) = y.toNat.testBit b.val) : byte c a = y := by
  apply UInt8.toNat_inj.mp
  rw [byte_nat, ← bitValue_of_testBit y.toNat 8 y.toNat_lt]
  exact bitValue_congr _ fun b hb => h ⟨b,hb⟩

private theorem byteWires (c : Nat → Bool) (a : Nat) :
    wires c a 8 = bits (byte c a).toNat 8 := by rw [byte_nat, MatrixRows.wireBits]

variable {g i}

private theorem endpointWires (w : RowWiring g i) (e : Fin 4) :
    wires (heCol g i) (8*e.val) 8 = bits (Hints.endpoint (raw g i) e.val).toNat 8 := by
  rw [byteWires, (raw_hint g i).2.2 e, byte_eq _ _ _ (w.hintEndpoint e)]

private theorem heModel (v : Bytes) : Hints.endpointRow v =
    (Gates.heWords (bits (Hints.count v 0) 8) (bits (Hints.count v 1) 8)
      (bits (Hints.count v 2) 8) (bits (Hints.count v 3) 8)).allocate 0xfeffffff := rfl

private theorem hdModel (v : Bytes) (s : Fin 128) (y py : UInt8) :
    Hints.slotRow v s y py =
    (Gates.hdWords (bits (Hints.count v 0) 8) (bits (Hints.count v 1) 8)
      (bits (Hints.count v 2) 8) (bits (Hints.count v 3) 8) (bits y.toNat 8)
      (bits py.toNat 8) (wires (slotPublic s) 0 8) (slotPublic s 8)).allocate
      0x1ffffffffffffffff := rfl

theorem endpoint_accepts (w : RowWiring g i) :
    ∃ aux, (Hints.endpointRow (raw g i)).accepts aux (fun _ => True) := by
  have eq : HintEnds (heCol g i) = Hints.endpointRow (raw g i) := by
    rw [heModel]
    unfold HintEnds Gates.he
    apply congrArg (fun pr => Program.allocate pr _)
    rw [show wires (heCol g i) 0 8 = _ from endpointWires w 0,
      show wires (heCol g i) 8 8 = _ from endpointWires w 1,
      show wires (heCol g i) 16 8 = _ from endpointWires w 2,
      show wires (heCol g i) 24 8 = _ from endpointWires w 3]
    rfl
  exact ⟨_, eq ▸ w.he⟩

private theorem source (w : RowWiring g i) (s : Fin 128) :
    Hints.Source (raw g i) s.val (byte (hdCol g i s) 32) (byte (hdCol g i s) 40) := by
  by_cases hs : s.val < 80
  · apply ((raw_hint g i).2.1 ⟨s.val, hs⟩ _ _).mpr
    refine ⟨byte_eq _ _ _ (fun b => (w.hintIndex s hs b).1), ?_⟩
    by_cases hz : s.val = 0
    · simp only [hz, ite_true]
      apply byte_eq
      intro b
      simpa [hz] using (w.hintIndex s hs b).2
    · simp only [hz, ite_false]
      apply byte_eq
      intro b
      exact ((w.hintIndex s hs b).2.trans (ite_eq_right hz)).trans
        ((w.hintIndex ⟨s.val-1, by lia⟩ (by dsimp; lia) b).1)
  · exact fun h => (hs h).elim

private theorem viewWires (w : RowWiring g i) (s : Fin 128) (e : Fin 4) :
    wires (hdCol g i s) (8*e.val) 8 = bits (Hints.endpoint (raw g i) e.val).toNat 8 := by
  apply Eq.trans _ (endpointWires w e)
  apply List.map_congr_left
  intro b hb
  simp only [hdCol, ite_eq_left (show 8*e.val+b < 32 by have := List.mem_range.mp hb; lia)]

theorem slot_accepts (w : RowWiring g i) (s : Fin 128) : Hints.Slot (raw g i) s (tag g i s) := by
  let c := hdCol g i s
  let d := HintDecode c (slotPublic s)
  have eq : d = Hints.slotRow (raw g i) s (byte c 32) (byte c 40) := by
    rw [hdModel]
    unfold d HintDecode Gates.hd
    apply congrArg (fun pr => Program.allocate pr _)
    dsimp only [c]
    rw [show wires (hdCol g i s) 0 8 = _ from viewWires w s 0,
      show wires (hdCol g i s) 8 8 = _ from viewWires w s 1,
      show wires (hdCol g i s) 16 8 = _ from viewWires w s 2,
      show wires (hdCol g i s) 24 8 = _ from viewWires w s 3,
      byteWires _ 32, byteWires _ 40]
    rfl
  refine ⟨_, _, source w s, wires c 48 65, ?_⟩
  rw [← eq]
  exact accept_read (w.hd s) rfl

end MldsaGkr.Bridge.CommittedHint
