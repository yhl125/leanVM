import MldsaGkr.Proof.Protocol.LinearEval
import MldsaGkr.Proof.Protocol.StageTargets
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Bridge MldsaGkr.Reduction LinearConsistency
open MldsaGkr.Bridge.PhysicalGadgets MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.MatrixRows
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
noncomputable section

abbrev BitForm := Bool × List Nat
def tap (a : Nat) : BitForm := (false,[a])
def portBits (t : ConstraintTable) (r : Nat) (key : String) (b : Nat) : BitForm :=
  let f := portForm t key b
  (f.1,f.2.map (columnOffset t r))

def bitFormRead {P} (g : Records.Stack P) (i : Fin P) (f : BitForm) :=
  f.2.foldl (fun v a => v ^^ plane g i a) f.1
def bitFormRow {p} (i : Fin (2^p)) (f : BitForm) : SparseRow E p :=
  Pi.single none (FixedProjection.bitE f.1) + (f.2.map (cellRow i)).sum

local macro "cellValue" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Matrix `MldsaGkr.Reduction.LinearConsistency.cell_value))

theorem form_physical {p} (g : Records.Stack (2^p)) (i : Fin (2^p)) (f : BitForm) :
    rowValue g (bitFormRow i f) = FixedProjection.bitE (bitFormRead g i f) := by
  have cc (v : E) : rowValue g (Pi.single none v) = v := by simp [rowValue,lhs]
  rw [bitFormRow,map_add,cc,map_list_sum,List.map_map]
  rcases f with ⟨start,as⟩
  change _ + (as.map (fun a => rowValue g (cellRow i a))).sum =
    FixedProjection.bitE (as.foldl _ start)
  induction as generalizing start with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,cellValue]
    rw [←ih,FixedProjection.bitE_xor,add_assoc]
    simp only [cellValue]

def formEvalAt (one : E) (bit : Nat → E) (f : BitForm) :=
  (if f.1 then one else 0) + (f.2.map bit).sum

theorem form_linear {p} (M : SparseRow E p →ₗ[E] E) (i : Fin (2^p)) (w one : E) (bit : Nat → E)
    (hc : ∀ a, M (cellRow i a) = w * bit a) (h1 : M (Pi.single none 1) = w * one) (f : BitForm) :
    M (bitFormRow i f) = w * formEvalAt one bit f := by
  rw [bitFormRow,map_add,map_list_sum,List.map_map,formEvalAt,mul_add]
  have c : M (Pi.single none (FixedProjection.bitE f.1)) = w * (if f.1 then one else 0) := by
    cases f.1
    · simp [FixedProjection.bitE]
    · exact h1
  rw [c]
  apply congrArg ((w * (if f.1 then one else 0)) + ·)
  simpa only [Function.comp_def,hc] using List.sum_map_mul_left f.2 bit w

def oldBits (pi h r b : Nat) : BitForm :=
  if h > 0 then tap (outputBase pi (h-1) b+r)
  else if 8 ≤ pi ∧ pi < 12 then
    if b < 13 then (false,[]) else tap (Records.Field.pk.base + 256 + 10*((pi-8)*256+r)+b-13)
  else if pi < 4 then portBits .zd (256*pi+r) "zc" b
  else if pi < 8 then portBits .rd (256*(pi-4)+r) "r" b
  else if b = 0 ∨ b ≥ 13 then portBits .sb (256*39+r) "cur" (if b ≥ 13 then 1 else 0)
  else (false,[])

private theorem port_data :
    (∀ b : Fin 23, portForm .zd "zc" b = (0x1e000.testBit b,zdTaps b)) ∧
    (∀ b : Fin 23, portForm .rd "r" b = (false,[b.val])) ∧
    (∀ b : Fin 2, portForm .sb "cur" b = (false,[11+b.val])) := by decide +kernel

private theorem planeBit_eq {P} (g : Records.Stack P) (i : Fin P) (base b : Nat) (r : Fin 1024) :
    StageZero.planeBit g i base b r = plane g i (base+1024*b+r.val) := by
  by_cases fit : (base+1024*b+r.val)/64 < 65536 <;> simp [StageZero.planeBit,plane,localWord,fit]

private theorem tap_read {P} (g : Records.Stack P) (i : Fin P) (a : Nat) :
    bitFormRead g i (tap a) = plane g i a := by simp [bitFormRead,tap]

private theorem pk_plane {P} (g : Records.Stack P) (i : Fin P) (r : Fin 4) (t : Fin 256)
    (b : Nat) (hb : b < 10) : StageZero.pkBit g i r t b =
    plane g i (Records.Field.pk.base + 256 + 10*(256*r.val+t.val) + b) := by
  have hr := r.isLt
  have ht := t.isLt
  have fit : (Records.Field.pk.base + 256 + 10*(256*r.val+t.val) + b)/64 < 65536 := by
    simp only [Records.Field.base]
    lia
  simp only [StageZero.pkBit,hb,dite_true,Records.sourceBit,Records.address,plane,localWord,
    ←Nat.add_assoc,fit,dite_true]

set_option maxRecDepth 10000 in
theorem old_physical {P} (g : Records.Stack P) (i : Fin P) (m : Fin 13) (s : Fin 8)
    (r : Fin 256) (b : Fin 23) :
    bitFormRead g i (oldBits m s r b) = stageBit g i m s.castSucc r b := by
  by_cases hs : s.val = 0
  · simp only [oldBits,hs,lt_irrefl,ite_false,stageBit,Fin.val_castSucc,ite_true,initial]
    by_cases hz : m.val < 4
    · simp only [hz,dite_true,ite_true,not_le_of_gt (by lia : m.val<8),false_and,ite_false]
      simp only [portBits,port_data.1 b,bitFormRead,List.foldl_map,zdAffine,StageZero.zdCol,planeBit_eq]
      congr 1
      funext v c
      change (v ^^ plane g i (1641472 + 1024*c + (256*m.val+r.val))) = _
      simp [MldsaGkr.Lattice.rowAddr,Nat.add_comm r.val]
    · simp only [hz,dite_false,ite_false]
      by_cases hw : m.val < 8
      · simp only [hw,not_le_of_gt hw,false_and,ite_false,dite_true]
        rw [portBits,port_data.2.1 b,planeBit_eq]
        simp only [bitFormRead,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Bool.false_bne,ite_true]
        change plane g i (1447936+1024*b.val+(256*(m.val-4)+r.val)) = _
        simp [MldsaGkr.Lattice.rowAddr,Nat.add_comm r.val]
      · simp only [hw,ite_false,dite_false,Nat.le_of_not_gt hw,true_and]
        by_cases ht : m.val < 12
        · simp only [ht,ite_true,dite_true]
          split_ifs with bit
          · rfl
          · rw [tap_read,pk_plane _ _ _ _ _ (by have := b.isLt; lia)]
            congr 1
            change Records.Field.pk.base + 256 + 10*((m.val-8)*256+r.val)+b.val-13 =
              Records.Field.pk.base + 256 + 10*(256*(m.val-8)+r.val)+(b.val-13)
            rw [Nat.mul_comm (m.val-8) 256]
            lia
        · have cur₁ : portForm .sb "cur" 1 = (false,[12]) := rfl
          have cur₀ : portForm .sb "cur" 0 = (false,[11]) := rfl
          simp only [ht,ite_false,dite_false,BallCells.inputBit,BallCells.current]
          by_cases big : 13 ≤ b.val
          · have nz : b.val ≠ 0 := by lia
            simp only [big,nz,or_true,ite_true,ite_false,portBits]
            simp [cur₁,bitFormRead,BallCells.col,columnOffset,Table.base,Table.height,←Nat.add_assoc]
          · by_cases z : b.val = 0
            · simp only [z,true_or,ite_true,portBits]
              simp [cur₀,bitFormRead,BallCells.col,columnOffset,Table.base,Table.height,←Nat.add_assoc]
            · simp [big,z,bitFormRead]
  · simp [oldBits,stageBit,hs,Nat.pos_of_ne_zero hs,tap_read]

end
end MldsaGkr.Proof.Protocol

