import MldsaGkr.Bridge.StageZero
import MldsaGkr.Bridge.RejectionPrefix

namespace MldsaGkr.Bridge.MatrixRows
open MldsaGkr.Rows MldsaGkr.Rows.Gates MLDSA.Spec MLDSA.Lemmas.ZEncoding Records RejectionPrefix

def localWord {P : Nat} (g : Stack P) (p : Fin P) (w : Nat) : BitVec 64 :=
  if h : w < 65536 then
    g ⟨p.val + P*w, calc
      _ < P*(w+1) := by rw [Nat.mul_succ]; lia
      _ ≤ P*65536 := Nat.mul_le_mul_left _ h⟩
  else 0

def plane {P : Nat} (g : Stack P) (p : Fin P) (offset : Nat) :=
  (localWord g p (offset/64)).getLsbD (offset%64)

def stream (r j : Fin 4) := 4*r.val+j.val

def xaCol {P : Nat} (g : Stack P) (p : Fin P) (r j : Fin 4) (u b : Nat) :=
  plane g p (786432 + 8192*b + 512*stream r j + u)

def ahValue {P : Nat} (g : Stack P) (p : Fin P) (a : Fin 4096) :=
  bitValue (fun b => plane g p (1327104 + 4096*b + a.val)) 23

def xs {P : Nat} (g : Stack P) (p : Fin P) (r j : Fin 4) (block lane : Nat) :=
  let σ := stream r j
  let spare := 25*σ+lane
  localWord g p (if block < 5 then 8*σ+block+1+128*lane
    else spare/14 + 128*(50+spare%14))

def val (c : Nat → Bool) := bitValue c 23
def ord (c : Nat → Bool) := bitValue (fun b => c (23+b)) 9
def out (c : Nat → Bool) (name : String) := port name ((MatrixAccept c).read c 32).2

/-- The product gate is MatrixAccept own column 55. -/
theorem em_column (c : Nat → Bool) : out c "em" = [c 55] := by cbv

/-- The MatrixCandidate bit address and both MatrixCounter equations use the committed columns. -/
structure RowWiring {P : Nat} (g : Stack P) (p : Fin P) (r j : Fin 4) : Prop where
  accept : ∀ u < 512, let c := xaCol g p r j u
    (MatrixAccept c).accepts (wires c 32 33) (fun _ => True)
  matrixCandidate : ∀ u < 336, ∀ b < 23, let t := 24*(u%56)+b
    xaCol g p r j u b = (xs g p r j (u/56) (t/64)).getLsbD (t%64)
  seed : wires (xaCol g p r j 0) 23 9 = bits 0 9
  copy : ∀ u < 511, wires (xaCol g p r j (u+1)) 23 9 = out (xaCol g p r j u) "nxt"

theorem wireBits (c : Nat → Bool) (s w : Nat) :
    wires c s w = bits (bitValue (fun b => c (s+b)) w) w := by
  apply List.map_congr_left
  intro b hb
  exact (bitValue_testBit (fun b => c (s+b)) w b (List.mem_range.mp hb)).symm

theorem counter_read {c : Nat → Bool} {s w n : Nat}
    (eq : wires c s w = bits n w) :
    bitValue (fun b => c (s+b)) w = n % 2^w := by
  have h := congrArg value eq
  rwa [wireBits, value_bits_lt _ _ (bitValue_lt _ _), value_bits] at h

theorem xa_ports (c : Nat → Bool) (h : (MatrixAccept c).accepts (wires c 32 33) (fun _ => True)) :
    out c "em" = [decide (val c < q ∧ ord c < 256)] ∧
    out c "nxt" = bits (ord c + (decide (val c < q)).toNat) 9 := by
  have v : wires c 0 23 = bits (val c) 23 := by simpa [val] using wireBits c 0 23
  have o : wires c 23 9 = bits (ord c) 9 := wireBits c 23 9
  have hv : val c < 2^23 := bitValue_lt _ _
  have ho : ord c < 2^9 := bitValue_lt _ _
  have high : (bits (ord c) 9)[8]! = decide (256 ≤ ord c) := by
    simp [bits, Nat.testBit_eq_decide_div_mod_eq, getElem!_pos]
    lia
  have lookup (a b : List Bool) (e : Bool) (nxt : List Bool) :
      port "em" [("v",a),("ord",b),("em",[e]),("nxt",nxt)] = [e] ∧
      port "nxt" [("v",a),("ord",b),("em",[e]),("nxt",nxt)] = nxt := ⟨rfl,rfl⟩
  simp only [out, (accepted_eval h).2]
  simp only [MatrixAccept, Program.eval_allocate, xa, v, o, Program.eval_bind,
    Program.eval_pure, constant_bits, eval_and, high]
  simp (disch := simp) only [eval_sub, eval_add, value_append, bits_length, value_bits,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt ho, value,
    Nat.mul_zero, Nat.add_zero, lookup]
  change [(!(decide (8380417 ≤ val c)) && !(decide (256 ≤ ord c)))] = _ ∧
    bits (ord c + (!(decide (8380417 ≤ val c))).toNat) 9 = _
  by_cases small : val c < 8380417 <;> by_cases emit : ord c < 256 <;>
    simp [q, Nat.le_of_not_gt, Nat.not_le.mpr, *]

end MldsaGkr.Bridge.MatrixRows
