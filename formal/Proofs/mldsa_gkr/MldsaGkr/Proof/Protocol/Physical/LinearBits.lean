import MldsaGkr.Proof.Protocol.Physical.LinearRead
import MldsaGkr.Proof.Protocol.Physical.LinearPins

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets (params tableData columnOffset portForm publicBit base iw term)
open Rows Rows.Parametric
open Profiles (Variant layout)
open Bridge.Sets (View Stack bitAt position slots streams ballStart)
open Reduction.FixedProjection (bitE)
open MldsaGkr.Reduction.RowConstraints (Wire Form)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Linear
noncomputable section

variable (v : Variant)
set_option maxRecDepth 65536

namespace LocalWiring
open Bridge.Sets (xa sc sj sb zd rd hd he digit responsePort pickSet)
open MldsaGkr.Reduction.Sets (pins LinearBits CopyBits)
open MldsaGkr.Verifier.Sets (flatIds)
variable (x : View)
set_option maxHeartbeats 1400000

def dim (id : Nat) := (Verifier.Sets.Data.wiringDimensions v).getD id 0

def Vanish := ∀ id ∈ flatIds, ∀ j < 2^dim v id,
    Verifier.Sets.incidence v (fun k => bitE (bitAt x k)) 1 id j = 0

private theorem vanish {a b : Bool} (h : (bitE a : E) + bitE b = 0) : (a ^^ b) = false := by
  rw [←Reduction.FixedProjection.bitE_xor] at h
  cases e : a ^^ b
  · rfl
  · simp [e] at h

private theorem ret0 (z : E) : (pure z : Id E) = z := rfl

variable (h : Vanish v x)
include h

theorem response : pins (params v) x .responseBits := by
  intro i hi j hj b hb
  have eq := h 0 (by decide) (32*(256*i+j)+b) (by
    have : (params v).l ≤ 8 := by cases v <;> decide
    rw [show dim v 0 = 16 by cases v <;> rfl]
    omega)
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show (32*(256*i+j)+b)/32 = 256*i+j by omega,
    show (32*(256*i+j)+b)%32 = b by omega,show ¬256*i+j ≥ 256*(params v).l by omega,
    show ¬b ≥ 20 by omega, decide_false,Bool.false_or,Bool.false_eq_true,ite_false] at eq
  change scalar v x .zd (256*i+j) "f" b + _ = 0 at eq
  rw [scalar_eq v x (w:=20) (by cases v <;> decide) _ _ hb,zd_f,wires_at _ _ _ _ hb,Nat.zero_add] at eq
  rw [signature v x i j b hi hj hb]
  exact vanish eq

theorem high_bits : pins (params v) x .highBits := by
  intro i hi j hj b hb
  have eq := h 7 (by decide) (8*(256*i+j)+b) (by
    have : (params v).k ≤ 8 := by cases v <;> decide
    rw [show dim v 7 = 14 by cases v <;> rfl]
    omega)
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show (8*(256*i+j)+b)/8 = 256*i+j by omega,
    show (8*(256*i+j)+b)%8 = b by omega,show ¬256*i+j ≥ 256*(params v).k by omega,
    show ¬b ≥ 4 by omega, decide_false,Bool.false_or,Bool.false_eq_true,ite_false] at eq
  change _ + scalar v x .rd (256*i+j) "digit" b = 0 at eq
  rw [scalar_eq v x (w:=4) (by cases v <;> decide) _ _ hb,rd_digit] at eq
  rw [high v x i j b hi hj hb]
  exact vanish eq

theorem candidate : pins (params v) x .matrixCandidate := by
  intro s hs u hu b hb
  have eq := h 8 (by decide) (32*(512*s+u)+b) (by
    have : 32*512*streams (params v) ≤ 2^dim v 8 := by cases v <;> decide
    omega)
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show (32*(512*s+u)+b)/32 = 512*s+u by omega,
    show (32*(512*s+u)+b)%32 = b by omega,show (512*s+u)/512 = s by omega,
    show (512*s+u)%512 = u by omega,show ¬s ≥ streams (params v) by omega,
    show ¬u ≥ 336 by omega,show ¬b ≥ 23 by omega,decide_false,Bool.false_or,
    Bool.false_eq_true,ite_false] at eq
  change scalar v x .xa (512*s+u) "v" b + _ = 0 at eq
  rw [scalar_eq v x (w:=23) (by cases v <;> decide) _ _ hb,xa_v,wires_at _ _ _ _ hb,Nat.zero_add] at eq
  rw [matrix v x s u b hu hb]
  exact vanish eq

theorem challenge_byte : pins (params v) x .challengeByte := by
  intro u hu b hb
  have eq := h 10 (by decide) (8*u+b) (by rw [show dim v 10 = 12 by cases v <;> rfl]; omega)
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show (8*u+b)/8 = u by omega,show (8*u+b)%8 = b by omega,
    show ¬8*u+b ≥ 264*8 by omega,ite_false] at eq
  change scalar v x .sc u "y" b + _ = 0 at eq
  rw [scalar_eq v x (w:=8) (by cases v <;> decide) _ _ hb,sc_y,wires_at _ _ _ _ hb,Nat.zero_add] at eq
  rw [challenge v x u b hu hb]
  exact vanish eq

theorem sign_bit : pins (params v) x .signBit := by
  intro r hr
  have eq := h 12 (by decide) r (hr.trans_le (by cases v <;> decide))
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show ¬r ≥ (params v).τ by omega,ite_false] at eq
  change scalar v x .sj r "s" 0 + _ = 0 at eq
  rw [scalar_eq v x (w:=1) (by cases v <;> decide) _ _ (by decide),sj_s] at eq
  rw [sign v x r hr]
  exact vanish eq

theorem message : pins (params v) x .messagePrefix := by
  intro b hb
  have eq := h 16 (by decide) b (hb.trans_le (by cases v <;> decide))
  rw [← incidence_eq] at eq
  simp only [incidence,Id.run,ret0,show ¬b ≥ 320 by omega,ite_false] at eq
  have e : base v 16 = pickSet (params v) 3211776 5559808 ∧
      base v 14 = pickSet (params v) 4060160 6690816 := by cases v <;> exact ⟨rfl,rfl⟩
  rw [←e.1,←e.2]
  split
  · rename_i lt
    rw [ite_eq_left lt, Nat.add_sub_assoc (by omega : 16 ≤ b)] at eq
    exact vanish eq
  · rename_i ge
    rw [ite_eq_right ge] at eq
    exact vanish eq

theorem xa_counter : pins (params v) x .matrixCounter := by
  intro s hs u hu
  have size := printed_len v x (t:=.xa) (s:="nxt") (w:=9) (by cases v <;> decide) (512*s+(u-1))
  rw [xa_nxt] at size
  constructor
  · split <;> simp [wires,bits,size]
  intro b hb
  simp only [wires,List.length_map,List.length_range] at hb
  have eq := h 9 (by decide) (16*(512*s+u)+b) (by
    have : 16*512*streams (params v) ≤ 2^dim v 9 := by cases v <;> decide
    omega)
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show (16*(512*s+u)+b)/16 = (512*s+u) by omega,
    show (16*(512*s+u)+b)%16 = b by omega,show (512*s+u)%512 = u by omega,
    show ¬512*s+u ≥ 512*streams (params v) by omega,decide_false,Bool.false_or,Bool.false_eq_true,show ¬b ≥ 9 by omega,ite_false] at eq
  change scalar v x .xa (512*s+u) "ord" b + _ = 0 at eq
  rw [scalar_eq v x (w:=9) (by cases v <;> decide) _ _ hb,xa_ord] at eq
  by_cases z : u = 0
  · rw [ite_eq_left z] at eq
    rw [ite_eq_left z,bits_at _ _ _ hb,Nat.zero_testBit]
    exact vanish eq
  · rw [ite_eq_right z,show (512*s+u)-1 = (512*s+(u-1)) by omega,←scalar,scalar_eq v x (w:=9) (by cases v <;> decide) _ _ hb,
      xa_nxt] at eq
    rw [ite_eq_right z]
    exact vanish eq

theorem sc_counter : pins (params v) x .challengeCounter := by
  intro u hu
  have size := printed_len v x (t:=.sc) (s:="nxt") (w:=6) (by cases v <;> decide) (u-1)
  rw [sc_nxt] at size
  constructor
  · split <;> simp [wires,bits,size]
  intro b hb
  simp only [wires,List.length_map,List.length_range] at hb
  have eq := h 11 (by decide) (8*u+b) (by
    rw [show dim v 11 = 12 by cases v <;> rfl]
    omega)
  rw [← incidence_eq] at eq
  simp only [incidence,form_eq,Id.run,ret0,show (8*u+b)/8 = u by omega,
    show (8*u+b)%8 = b by omega,show ¬b ≥ 6 by omega,ite_false] at eq
  change scalar v x .sc u "n" b + _ = 0 at eq
  rw [scalar_eq v x (w:=6) (by cases v <;> decide) _ _ hb,sc_n] at eq
  by_cases z : u = 0
  · rw [ite_eq_left z] at eq
    rw [ite_eq_left z,bits_at _ _ _ hb,Nat.zero_testBit]
    exact vanish eq
  · rw [ite_eq_right z,←scalar,scalar_eq v x (w:=6) (by cases v <;> decide) _ _ hb,
      sc_nxt] at eq
    rw [ite_eq_right z]
    exact vanish eq

theorem recurrence : pins (params v) x .challengeRecurrence := by
  intro r hr k
  have bit (b : Nat) (hb : b < 2) :
      ((printed v x .sb (256*r+k.val) "cur")[b]! ^^
        (if r = 0 then false else (printed v x .sb (256*(r-1)+k.val) "nxt")[b]!)) = false := by
    have eq := h 13 (by decide) (2*(256*r+k.val)+b) (by
      have : (params v).τ < 64 := by cases v <;> decide
      rw [show dim v 13 = 15 by cases v <;> rfl]
      omega)
    rw [←incidence_eq] at eq
    simp only [incidence,form_eq,Id.run,ret0,show (2*(256*r+k.val)+b)/2 = 256*r+k.val by omega,
      show (2*(256*r+k.val)+b)%2 = b by omega,
      show ¬256*r+k.val ≥ 256*((params v).τ+1) by omega,ite_false] at eq
    change scalar v x .sb (256*r+k.val) "cur" b + _ = 0 at eq
    rw [scalar_eq v x (w:=2) (by cases v <;> decide) _ _ hb] at eq
    split
    · rw [ite_eq_left (by omega : 256*r+k.val < 256)] at eq
      exact vanish eq
    · rw [ite_eq_right (by omega : ¬256*r+k.val < 256),
        show 256*r+k.val-256=256*(r-1)+k.val by omega,←scalar,
        scalar_eq v x (w:=2) (by cases v <;> decide) _ _ hb] at eq
      exact vanish eq
  have a := bit 0 (by decide)
  have d := bit 1 (by decide)
  rw [sb_cur] at a d
  dsimp only
  rw [←sb_nxt]
  split
  · rename_i z
    rw [ite_eq_left z] at a d
    exact ⟨a,d⟩
  · rename_i nz
    rw [ite_eq_right nz] at a d
    exact ⟨a,d⟩

theorem endpoint : pins (params v) x .hintEndpoint := by
  intro i hi
  constructor
  · simp [wires,endWires,bits]
  intro b hb
  simp only [wires,List.length_map,List.length_range] at hb
  have eq := h 15 (by decide) (8*i+b) (by
    have : (params v).k ≤ 8 := by cases v <;> decide
    rw [show dim v 15 = 6 by cases v <;> rfl]
    omega)
  rw [←incidence_eq] at eq
  have lt : 8*i+b < 8*(params v).k := by omega
  simp only [incidence,form_eq,Id.run,ret0,not_le.mpr lt,ite_false] at eq
  change scalar v x .he 0 "e" (8*i+b) + _ = 0 at eq
  rw [scalar_eq v x (w:=8*(params v).k) (by cases v <;> decide) _ _ lt,he_e,
    wires_at _ _ _ _ lt,Nat.zero_add] at eq
  rw [wires_at _ _ _ _ hb,endWires,bits_at _ _ _ hb]
  change (_ ^^ (Bridge.Sets.hints (params v) x)[(params v).ω+i]!.toNat.testBit b) = false
  rw [hint v x _ _ (by omega) hb,show 8*((params v).ω+i)+b=8*(params v).ω+(8*i+b) by omega,
    ←Nat.add_assoc]
  exact vanish eq

theorem hint_index : pins (params v) x .hintIndex := by
  intro i hi
  constructor
  · constructor
    · simp [wires,bits]
    intro b hb
    simp only [wires,List.length_map,List.length_range] at hb
    have eq := h 14 (by decide) (8*i.val+b) (by rw [show dim v 14 = 11 by cases v <;> rfl]; omega)
    rw [←incidence_eq] at eq
    simp only [incidence,form_eq,Id.run,ret0,show (8*i.val+b)%1024/8 = i.val by omega,
      show (8*i.val+b)%8 = b by omega,show 8*i.val+b < 1024 by omega,not_le.mpr hi,
      ite_false,ite_true] at eq
    change scalar v x .hd i.val "y" b + _ = 0 at eq
    rw [scalar_eq v x (w:=8) (by cases v <;> decide) _ _ hb,hd_y] at eq
    rw [bits_at _ _ _ hb,hint v x _ _ (by omega) hb]
    exact vanish eq
  · constructor
    · split <;> simp [wires,bits]
    intro b hb
    simp only [wires,List.length_map,List.length_range] at hb
    have eq := h 14 (by decide) (1024+8*i.val+b) (by rw [show dim v 14 = 11 by cases v <;> rfl]; omega)
    rw [←incidence_eq] at eq
    simp only [incidence,form_eq,Id.run,ret0,show (1024+8*i.val+b)%1024/8 = i.val by omega,
      show (1024+8*i.val+b)%8 = b by omega,show ¬1024+8*i.val+b < 1024 by omega,
      not_le.mpr hi,ite_false] at eq
    change scalar v x .hd i.val "py" b + _ = 0 at eq
    rw [scalar_eq v x (w:=8) (by cases v <;> decide) _ _ hb,hd_py] at eq
    split
    · rename_i z
      rw [ite_eq_left z] at eq
      rw [bits_at _ _ _ hb,Nat.zero_testBit]
      exact vanish eq
    · rename_i nz
      rw [ite_eq_right nz,←scalar,scalar_eq v x (w:=8) (by cases v <;> decide) _ _ hb,
        hd_y v x ⟨i.val-1,by omega⟩] at eq
      exact vanish eq

theorem linearBits : LinearBits (params v) x := by
  intro f
  cases f
  · exact response v x h
  · exact high_bits v x h
  · exact candidate v x h
  · exact xa_counter v x h
  · exact challenge_byte v x h
  · exact sc_counter v x h
  · exact sign_bit v x h
  · exact recurrence v x h
  · exact hint_index v x h
  · exact endpoint v x h
  · exact message v x h

end LocalWiring
end
end MldsaGkr.Proof.Protocol.Physical
