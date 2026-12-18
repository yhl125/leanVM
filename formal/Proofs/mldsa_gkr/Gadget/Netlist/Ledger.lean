module

public import Gadget.Netlist.Packed

@[expose] public section
namespace Gadget.Netlist

/-- The row checks regroup each small source expression. Column checks cancel equal forms
    from different rows. Bin placement is arbitrary, and every row visits every bin. -/
structure Piece where
  terms : Linear
  bins : Array Nat

def binTerms : Nat → Nat → Linear
  | 0, _ => []
  | n+1, code =>
    let (f, r) := popForm code
    let w := r % 2^64
    let a : ℤ := (w/2 : Nat)
    (f, if w % 2 = 0 then a else -a) :: binTerms n (r / 2^64)

def Piece.bin (p : Piece) (i : Nat) :=
  let code := p.bins[i]?.getD 0
  binTerms (code % 256) (code / 256)

def Piece.check (p : Piece) (m : ℤ) (n : Nat) : Bool :=
  buckets m 4 ((p.terms ++ scale (-1) ((List.range n).flatMap p.bin)).flatMap expand)

def columnCheck (ps : List Piece) (m : ℤ) (i : Nat) :=
  buckets m 4 ((ps.flatMap (fun p => p.bin i)).flatMap expand)

private theorem by_buckets {m : ℤ} {xs : Linear} (v : Bits) (one : v 0 = true)
    (h : buckets m 4 (xs.flatMap expand) = true) : total v xs ≡ 0 [ZMOD m] := by
  rw [← expanded v one]
  exact buckets_zero v _ _ h

private theorem row_eq {m : ℤ} {n : Nat} {p : Piece} (v : Bits) (one : v 0 = true)
    (h : p.check m n = true) :
    total v p.terms ≡ total v ((List.range n).flatMap p.bin) [ZMOD m] := by
  have hh := by_buckets v one h
  rw [total_append, total_scale, neg_one_mul, ← sub_eq_add_neg] at hh
  simpa using hh.add_right (total v ((List.range n).flatMap p.bin))

private theorem constraintRows_add (v : Bits) (is : List Nat) (a b : Nat → Linear) :
    total v (is.flatMap fun i => a i ++ b i) = total v (is.flatMap a) + total v (is.flatMap b) := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [List.flatMap_cons, total_append, ih]; lia

private theorem rows_eq {m : ℤ} {n : Nat} (v : Bits) (one : v 0 = true) (ps : List Piece)
    (h : ps.all (fun p => p.check m n) = true) :
    total v (ps.flatMap Piece.terms) ≡
      total v ((List.range n).flatMap fun i => ps.flatMap (fun p => p.bin i)) [ZMOD m] := by
  induction ps with
  | nil =>
    have hz (is : List Nat) : is.flatMap (fun _ => ([] : Linear)) = [] := by
      induction is <;> simp [*]
    simp [hz, total]
  | cons p ps ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
    simp only [List.flatMap_cons, total_append, constraintRows_add]
    exact (row_eq v one hh).add (ih ht)

private theorem scaled_terms (v : Bits) (ls : List Linear) :
    total v ((ls.map (scale (-1))).flatten) = -total v ls.flatten := by
  induction ls with
  | nil => simp [total]
  | cons a as ih => simp [total_append, ih, add_comm]

theorem source_ledger (v : Bits) (s c : List Form) (spec : List Linear) (blocks : List (List Adder))
    (ps : List Piece) (links : ps.map Piece.terms =
      [wordTerms 1 s, wordTerms 1 c] ++ spec.map (scale (-1)) ++ blocks.map (List.flatMap Adder.terms)) :
    total v (wordTerms 1 s ++ wordTerms 1 c ++ scale (-1) spec.flatten ++
      blocks.flatten.flatMap Adder.terms) = total v (ps.flatMap Piece.terms) := by
  change _ = total v (ps.map Piece.terms).flatten
  rw [links]
  have hb : blocks.flatten.flatMap Adder.terms = (blocks.map (List.flatMap Adder.terms)).flatten := by
    clear links
    induction blocks with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_append, ih]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    total_append, total_scale, neg_one_mul, scaled_terms, hb, add_assoc]

theorem subtype_all {α : Type} {f : α → Bool} (xs : List {x // f x = true}) :
    (xs.map Subtype.val).all f = true := by
  exact List.all_eq_true.mpr fun i hi => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact a.property

theorem constraintRows_all {α : Type} {f : α → Bool} {xs : List (List α)} (h : xs.all (fun row => row.all f) = true) :
    xs.flatten.all f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    simpa [hx] using ih ht

theorem matrix_zero {m : ℤ} {n : Nat} (ps : List Piece)
    (rows : ps.all (fun p => p.check m n) = true)
    (cols : (List.range n).all (columnCheck ps m) = true) (v : Bits) (one : v 0 = true) :
    total v (ps.flatMap Piece.terms) ≡ 0 [ZMOD m] := by
  apply (rows_eq v one ps rows).trans
  generalize List.range n = is at cols ⊢
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp cols
    rw [List.flatMap_cons, total_append]
    simpa using (by_buckets v one hh).add (ih ht)

end Gadget.Netlist
