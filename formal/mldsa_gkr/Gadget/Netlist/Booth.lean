module

public import Gadget.Netlist.Windows
import Mathlib.Tactic.Ring

@[expose] public section
namespace Gadget.Netlist

theorem number_cons_int (v : Bits) (f : Form) (fs : List Form) :
    (number v (f::fs) : ℤ) = value v f + 2*number v fs := by
  cases h : parity v f <;> simp [number, Nat.bit, value, h]
  ring

theorem sign_complement (v : Bits) (fs : List Form) (s : Form) :
    (number v (fs.map (fun f => xorF f s)) : ℤ) =
    if parity v s then (2 : ℤ)^fs.length - 1 - (number v fs : ℤ) else (number v fs : ℤ) := by
  induction fs with
  | nil => simp [number]
  | cons f fs ih =>
    simp only [List.map_cons, number_cons_int, ih, List.length_cons, pow_succ, value, parity_xor]
    cases parity v f <;> cases parity v s <;> simp <;> ring

structure BoothDigit where
  two : Form
  parts : List (Form × Form)

def signForm (negative : Bool) (high : Form) := if negative then xorF [0] high else high
def BoothDigit.magnitude (d : BoothDigit) := d.parts.map fun (u,v) => xorF u v

def BoothDigit.terms (d : BoothDigit) (sign : Form) : Linear :=
  wordTerms 1 (d.magnitude.map fun f => xorF f sign) ++
    [(sign,1), (xorF [0] sign, 2^24), ([0], -(2^24))]

def partsCheck (g : Graph) (one two : Form) :
    List (Form × Form) → List Form → List Form → Bool
  | [], [], [] => true
  | (u,v)::us, x::xs, y::ys => g.computes u one x [] && g.computes v two y [] &&
      partsCheck g one two us xs ys
  | _, _, _ => false

def BoothDigit.check (d : BoothDigit) (g : Graph) (a : List Form) (prev low high : Form) : Bool :=
  let one := xorF low prev
  g.computes d.two (xorF high low) (xorF [0] one) [] &&
  decide (d.parts.length = 24) && partsCheck g one d.two d.parts (a ++ [[]]) ([] :: a)

private theorem parts_value {g : Graph} (p : Public) (u : Bits) (h1 : g.value p u 0 = true)
    (one two : Form) (e : ¬(parity (g.value p u) one = true ∧ parity (g.value p u) two = true))
    (ps : List (Form × Form)) (xs ys : List Form) (h : partsCheck g one two ps xs ys = true) :
    let v := g.value p u
    number v (ps.map fun (a,b) => xorF a b) =
      if parity v one then number v xs else if parity v two then number v ys else 0 := by
  let v := g.value p u
  induction ps generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [partsCheck, number]
  | cons pair ps ih =>
    rcases pair with ⟨a,b⟩
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨⟨ha,hb⟩, ht⟩ := (by simpa only [partsCheck, Bool.and_eq_true] using h)
        have aval : parity v a = (parity v one && parity v x) := by
          simpa [v, show ∀ v : Bits, parity v [] = false from fun _ => rfl] using g.computes_eq p u h1 ha
        have bval : parity v b = (parity v two && parity v y) := by
          simpa [v, show ∀ v : Bits, parity v [] = false from fun _ => rfl] using g.computes_eq p u h1 hb
        change number v (xorF a b :: _) = _
        have tail := ih xs ys ht
        change number v _ = (if parity v one then number v xs else if parity v two then number v ys else 0) at tail
        simp only [number, parity_xor, aval, bval, tail]
        change ¬(parity v one = true ∧ parity v two = true) at e
        change Nat.bit _ (if parity v one then _ else if parity v two then _ else 0) =
          (if parity v one then _ else if parity v two then _ else 0)
        cases ho : parity v one <;> cases ht' : parity v two <;> simp_all [v]

theorem BoothDigit.correct {g : Graph} (p : Public) (u : Bits) (one : g.value p u 0 = true)
    {d : BoothDigit} (neg : Bool) {a : List Form} {prev low high : Form}
    (h : d.check g a prev low high = true) :
    let v := g.value p u
    total v (d.terms (signForm neg high)) =
      (if neg then -1 else 1) * (number v a : ℤ) * (value v prev + value v low - 2*value v high) := by
  let v := g.value p u
  obtain ⟨⟨htwo,hlen⟩,hp⟩ := (by simpa only [BoothDigit.check, Bool.and_eq_true, decide_eq_true_eq] using h)
  have pzero : parity v [] = false := rfl
  have pone : parity v [0] = true := by simpa [v, parity] using one
  have ht : parity v d.two = ((parity v high ^^ parity v low) && !(parity v low ^^ parity v prev)) := by
    have hh := g.computes_eq p u one htwo
    change parity v d.two = (parity v [] ^^ (parity v (xorF high low) && parity v (xorF [0] (xorF low prev)))) at hh
    simpa only [parity_xor, pzero, pone, Bool.true_xor, Bool.false_xor] using hh
  have excl : ¬(parity v (xorF low prev) = true ∧ parity v d.two = true) := by
    rw [parity_xor, ht]
    cases parity v low <;> cases parity v prev <;> simp
  have mag := parts_value p u one _ _ excl _ _ _ hp
  change number v d.magnitude = _ at mag
  have az : number v (a ++ [[]]) = number v a := by simp [number_append, number, parity, Nat.bit]
  have za : number v ([] :: a) = 2 * number v a := by simp [number, Nat.bit, parity]
  change number v d.magnitude = (if parity v (xorF low prev) then _ else if parity v d.two then _ else 0) at mag
  rw [parity_xor, ht, az, za] at mag
  have hlen' : d.magnitude.length = 24 := by simpa [BoothDigit.magnitude] using hlen
  let sign := signForm neg high
  have hs : parity v sign = (neg ^^ parity v high) := by
    cases neg <;> simp [sign, signForm, parity_xor, pone]
  have hnot : parity v (xorF [0] sign) = !(parity v sign) := by simp [parity_xor, pone]
  change total v (d.terms sign) = _
  rw [BoothDigit.terms, total_append, word_total, one_mul, sign_complement, hlen', mag]
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, value,
    hnot, hs, show parity v [0] = true by simp [v, parity, one]]
  change _ = (if neg then -1 else 1) * (number v a : ℤ) *
    ((parity v prev).toNat + (parity v low).toNat - 2*((parity v high).toNat : ℤ))
  cases neg <;> cases parity v high <;> cases parity v low <;> cases parity v prev <;> simp <;> ring

def boothTerms (negative : Bool) : List Form → List BoothDigit → Linear
  | _ :: hi :: rest, d :: ds =>
    d.terms (signForm negative hi) ++ scale 4 (boothTerms negative rest ds)
  | _, _ => []

def boothCheck (g : Graph) (a : List Form) (prev : Form) : List Form → List BoothDigit → Bool
  | [], [] => decide (prev = [])
  | lo :: hi :: rest, d :: ds => d.check g a prev lo hi && boothCheck g a hi rest ds
  | _, _ => false

theorem booth_total {g : Graph} (p : Public) (u : Bits) (one : g.value p u 0 = true)
    (neg : Bool) (a : List Form) (prev : Form) (zs : List Form) (ds : List BoothDigit)
    (h : boothCheck g a prev zs ds = true) :
    let v := g.value p u
    total v (boothTerms neg zs ds) =
      (if neg then -1 else 1) * (number v a : ℤ) * ((number v zs : ℤ) + value v prev) := by
  let v := g.value p u
  induction ds generalizing prev zs with
  | nil =>
    cases zs with
    | nil =>
      have he : prev = [] := of_decide_eq_true h
      simp [he, boothTerms, total, number, value, parity]
    | cons x xs => cases xs <;> contradiction
  | cons d ds ih =>
    cases zs with
    | nil => contradiction
    | cons lo zs =>
      cases zs with
      | nil => contradiction
      | cons hi rest =>
        obtain ⟨hd, ht⟩ := Bool.and_eq_true_iff.mp h
        change total v (_ ++ _) = _
        rw [total_append, d.correct p u one neg hd, total_scale, ih hi rest ht]
        simp only [number_cons_int]
        ring

def productTerms (negative : Bool) (z : Nat) (ds : List BoothDigit) :=
  boothTerms negative (inputForms z 23 ++ [[]]) ds

def productCheck (g : Graph) (a z : Nat) (ds : List BoothDigit) :=
  boothCheck g (inputForms a 23) [] (inputForms z 23 ++ [[]]) ds

theorem product_total {g : Graph} (p : Public) (u : Bits) (one : g.value p u 0 = true)
    {a z : Nat} {ds : List BoothDigit} (neg : Bool) (h : productCheck g a z ds = true)
    (ha : a+23 ≤ g.inputs) (hz : z+23 ≤ g.inputs) :
    total (g.value p u) (productTerms neg z ds) =
      (if neg then -1 else 1) * ((decode u a 23).val : ℤ) * (decode u z 23).val := by
  simpa [productTerms, number_append, number, parity, value, Nat.bit,
    input_value p u ha, input_value p u hz] using
    booth_total p u one neg (inputForms a 23) [] (inputForms z 23 ++ [[]]) ds h

end Gadget.Netlist
