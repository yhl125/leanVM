import InnerProver.Pack.Slices

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec

def hintPart (x : Signed) := (sig x).extract 2336 2420
def cur (x : Signed) (r : Nat) : UInt8 := if r < 80 then x.sig[2336+r]! else 0
def prev (x : Signed) (r : Nat) : UInt8 := if 0 < r && r < 80 then x.sig[2335+r]! else 0

def little : List UInt8 → Nat
  | [] => 0
  | u::us => u.toNat + (little us <<< 8)

theorem little_bit (us : List UInt8) (i : Nat) (hi : i < 8*us.length) :
    (little us).testBit i = Hints.byteCol us i := by
  induction us generalizing i with
  | nil => simp at hi
  | cons u us ih =>
    rw [little,split_bit _ _ u.toNat_lt]
    split
    · next h =>
      rw [Hints.byteCol,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]; rfl
    · next h =>
      rw [ih _ (by rw [List.length_cons] at hi; omega),Hints.byteCol,Hints.byteCol,
        show i/8 = (i-8)/8+1 by omega,List.getElem!_cons_succ,show (i-8)%8 = i%8 by omega]

theorem end_byte (x : Signed) (j : Nat) (hj : j < 4) :
    Hints.endpoint (hintPart x) j = x.sig[2416+j]! := by
  unfold Hints.endpoint hintPart
  rw [hint_byte x _ (by change 80+j < 84; omega),← Nat.add_assoc]
  rfl

private theorem ends_eq (x : Signed) :
    ends x = little (Hints.endpoints (hintPart x)) ∧ ends x < 2^32 := by
  have eq : ends x = x.sig[2416]!.toNat + (x.sig[2417]!.toNat <<< 8) +
      (x.sig[2418]!.toNat <<< 16) + (x.sig[2419]!.toNat <<< 24) := by
    unfold ends
    rw [show List.range 4 = [0,1,2,3] from rfl]
    simp
  rw [eq]
  simp (disch:=decide) only [Hints.endpoints,end_byte,little,Nat.shiftLeft_eq]
  have := x.sig[2416]!.toNat_lt
  have := x.sig[2417]!.toNat_lt
  have := x.sig[2418]!.toNat_lt
  have := x.sig[2419]!.toNat_lt
  norm_num1
  omega

theorem he_bits (x : Signed) (j : Nat) (hj : j < 32) :
    (ends x).testBit j = Hints.byteCol (Hints.endpoints (hintPart x)) j := by
  rw [(ends_eq x).1,little_bit _ _ hj]

theorem hd_val (x : Signed) (p : Position) (d : Decoded) (r : Nat) :
    valueAt x p d .hd r = ends x + ((cur x r).toNat <<< 32) + ((prev x r).toNat <<< 40) := by
  unfold cur prev
  rw [apply_ite UInt8.toNat,apply_ite UInt8.toNat,UInt8.toNat_zero]
  rfl

theorem hd_fields (x : Signed) (p : Position) (d : Decoded) (r b : Nat) :
    (valueAt x p d .hd r).testBit b =
      if b < 32 then (ends x).testBit b else if b < 40 then (cur x r).toNat.testBit (b-32)
      else (prev x r).toNat.testBit (b-40) := by
  have bd := (ends_eq x).2
  have le := (cur x r).toNat_lt
  rw [hd_val,split_bit _ _ (show ends x + ((cur x r).toNat <<< 32) < 2^40 by
    rw [Nat.shiftLeft_eq]; omega),split_bit _ _ bd]
  split_ifs <;> first | omega | rfl

theorem hd_bits (x : Signed) (p : Position) (d : Decoded) (r b : Nat) (hb : b < 48) :
    (valueAt x p d .hd r).testBit b =
      Hints.byteCol (Hints.endpoints (hintPart x) ++ [cur x r,prev x r]) b := by
  have eq : valueAt x p d .hd r = little (Hints.endpoints (hintPart x) ++ [cur x r,prev x r]) := by
    rw [hd_val,(ends_eq x).1]
    simp only [Hints.endpoints,List.cons_append,List.nil_append,little,Nat.shiftLeft_eq]
    omega
  rw [eq,little_bit _ _ hb]

theorem hd_circuit (x : Signed) (p : Position) (d : Decoded) (r : Fin 128) :
    circuit x p d .hd r = Hints.slotRow (hintPart x) r (cur x r) (prev x r) := by
  have eq := same_program .hd (publicBit .hd r) (fun b h => hd_bits x p d r b h)
  have pub : publicBit .hd r = (fun i => if i < 8 then r.val.testBit i else decide (r.val ≠ 0)) := by
    funext i
    simp [publicBit,Nat.mod_eq_of_lt (show r.val < 256 by omega)]
  rw [circuit,eq,pub]; rfl

variable {x : Signed} {p : Position} {d : Decoded} {w : Words}

theorem relation (h : RecordValues x w p d) : Hints.Relation (hintPart x) p.hints := by
  rw [h.hints,hint_iff]
  exact ((sigDecode_shape (sig x) x.sig.size_toArray _ _ _).mp h.fips.fields).2.2

theorem he_eval (h : RecordValues x w p d) (r : Nat) : Zeroes (circuit x p d .he r) := by
  have eq : circuit x p d .he r = Hints.endpointRow (hintPart x) :=
    same_program .he (publicBit .he r) (fun j hj => he_bits x j hj)
  rw [eq]
  exact ((Program.exists_accepts ..).mp (relation h).2.1).1

theorem hd_eval (h : RecordValues x w p d) (s : Fin 128) : Zeroes (circuit x p d .hd s) := by
  obtain ⟨_,endsOk,tags,slots,_⟩ := relation h
  obtain ⟨y,z,src,a⟩ := slots s
  rw [hd_circuit]
  by_cases lt : s.val < 80
  · obtain ⟨ey,ez⟩ := src lt
    have cy : cur x s = y := by rw [ey,cur,ite_eq_left lt,hintPart,hint_byte x _ (by omega)]
    have cz : prev x s = z := by
      rw [ez,prev]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      by_cases hz : s.val = 0
      · simp [hz]
      rw [ite_eq_right hz,ite_eq_left (show 0 < s.val ∧ s.val < 80 by omega),hintPart,
        hint_byte x _ (by omega),show 2336+(s.val-1) = 2335+s.val by omega]
    rw [cy,cz]
    exact ((Program.exists_accepts ..).mp a).1
  · have bd := (Hints.he_ok _).mp endsOk
    have le := bd.2.2.2
    have ok := (Hints.hd_ok _ s (cur x s) (prev x s) none bd).mpr
      ⟨by unfold Hints.OrderedAt; omega,by simp [cur,lt],by rw [ite_eq_right (by omega)]⟩
    exact ((Program.exists_accepts ..).mp ok).1

end MldsaGkr.Prover.Pack
