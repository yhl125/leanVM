import InnerProver.Pack.Ball

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open MLDSA.Lemmas.Parametric.Hints
open PhysicalProducts (encode hdBit hd_ports hdPoly parity)
open MldsaGkr.Rows.Hints (bucket_interval)
open PhysicalProducts (blocks fin_range)

variable {m : Nat} {g : Records.Stack (2^m)} {i : Fin (2^m)}
  {x : Signed} {p : Position} {d : Decoded} {w : Words}

def hWord (i : Fin (2^m)) (j f : Nat) := encode f j 0 3 i.val

theorem hd_port (g : Records.Stack (2^m)) (i : Fin (2^m)) (j : Nat) (hj : j < 80) :
    let c := rowCol g i .hd j
    let ps := ((HintDecode c (publicBit .hd j)).read c 48).2
    PhysicalProducts.emit g i .hd j = (Hints.entry ps).map (fun e => hWord i e.1 e.2) := by
  intro c ps
  have eq : hdBit g i j = c := by
    funext b
    dsimp only [c,hdBit,rowCol,column,columnOffset]
    split <;> rfl
  obtain ⟨act,poly,y⟩ := hd_ports c (publicBit .hd j)
  have rank : value (port "poly" ps) = hdPoly c := by
    simp only [ps,poly,hdPoly,value]; simp
  have byte : value (port "y" ps) = bitValue (fun b => c (32+b)) 8 := by
    unfold ps; rw [y,MatrixRows.wireBits,value_bits_lt _ _ (bitValue_lt _ _)]
  change (port "active" ps).headD false = _ at act
  simp only [PhysicalProducts.emit,PhysicalProducts.Table.mask,decide_eq_true hj,ite_true,eq,
    Hints.entry,act,rank,byte]
  split <;> rfl

theorem hint_at (v : RecordValues x w p d) (j : Fin 128) :
    Hints.entry (circuit x p d .hd j).eval.2 =
    if j.val < Hints.count (hintPart x) 3 then
      some (Hints.bucket (hintPart x) j.val,(cur x j).toNat) else none := by
  have ok := hd_eval v j
  have bd := (Hints.he_ok _).mp (relation v).2.1
  rw [hd_circuit] at ok ⊢
  exact ((Hints.hd_ok _ j (cur x j) (prev x j) _ bd).mp
    ((Program.exists_accepts ..).mpr ⟨ok,rfl⟩)).2.2

theorem active_interval (x : Signed) (j r : Nat) (hr : r < 4) (bd : Hints.Bounds (hintPart x))
    (lo : MLDSA.Lemmas.Parametric.Hints.endpoint 80 (hintPart x) r ≤ j) (hi : j < MLDSA.Lemmas.Parametric.Hints.endpoint 80 (hintPart x) (r+1)) :
    j < Hints.count (hintPart x) 3 ∧ Hints.bucket (hintPart x) j = r := by
  have e := bucket_interval (hintPart x) j ⟨r,hr⟩ bd
  apply e.mp
  cases r <;> simp [endpoint,Hints.count,Hints.endpoint,ω] at lo hi ⊢ <;> omega

theorem map_mask (xs : List Nat) (active : Nat → Bool) (f : Nat → BitVec 64) :
    xs.filterMap (fun j => if active j then some (f j) else none) = (xs.filter active).map f := by
  induction xs with
  | nil => rfl
  | cons j xs ih => cases h : active j <;> simp [h,ih]

namespace Layout

theorem hd_event (h : Layout g i x p d) (j : Nat) (hj : j < 80) :
    PhysicalProducts.emit g i .hd j =
      if j < Hints.count (hintPart x) 3 then
        some (hWord i (Hints.bucket (hintPart x) j) (hintPart x)[j]!.toNat) else none := by
  obtain ⟨_,v⟩ := h.values
  have e := h.output .hd j (by change j < 128; omega)
  change (HintDecode _ _).read _ 48 = _ at e
  rw [hd_port g i j hj]
  rw [e,hint_at v ⟨j,by omega⟩]
  have eq : cur x j = (hintPart x)[j]! := by
    rw [cur,ite_eq_left hj,hintPart,hint_byte x _ (by omega)]
  dsimp only
  rw [eq]
  by_cases lt : j < Hints.count (hintPart x) 3 <;> simp only [lt,↓reduceIte,Option.map_some,Option.map_none]

theorem rd_events (h : Layout g i x p d) (r : Fin 4) :
    (List.range 256).filterMap (fun f => PhysicalProducts.emit g i .rd (256*r.val+f)) =
      (positions p.hints r.val).map (hWord i r.val) := by
  obtain ⟨_,v⟩ := h.values
  unfold positions
  rw [← map_mask]
  apply List.filterMap_congr
  intro f hf
  have lt : f < 256 := List.mem_range.mp hf
  have e := h.primary .rd (256*r.val+f) 23 (by change _ < 1024; omega) (by decide)
  have qbound : roundVal p (256*r.val+f) < q := by
    rw [(cut_get p r ⟨f,lt⟩).2.1,(v.rounding r ⟨f,lt⟩).1]
    exact ZMod.val_lt _
  rw [rd_bits _ _ _ _ _ qbound] at e
  change MatrixRows.plane g i (1447936+1024*23+(256*r.val+f)) = hint p (256*r.val+f) at e
  simp only [PhysicalProducts.emit,PhysicalProducts.Table.mask,ite_true,e,hint,
    show (256*r.val+f)/256 = r.val by omega,show (256*r.val+f)%256 = f by omega,hWord]

theorem hd_prefix (h : Layout g i x p d) (k : Nat) (hk : k ≤ 4) :
    (List.range (MLDSA.Lemmas.Parametric.Hints.endpoint 80 (hintPart x) k)).filterMap (PhysicalProducts.emit g i .hd) =
    (List.range k).flatMap fun r => (positions p.hints r).map (hWord i r) := by
  obtain ⟨_,v⟩ := h.values
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_,⟨le,fit,_⟩,idx⟩ := v.hint_rows.1 k hk
    let a := MLDSA.Lemmas.Parametric.Hints.endpoint 80 (hintPart x) k
    let b := MLDSA.Lemmas.Parametric.Hints.endpoint 80 (hintPart x) (k+1)
    change a ≤ b at le
    change b ≤ 80 at fit
    change positions p.hints k = indices 80 (hintPart x) k at idx
    have bd := (Hints.he_ok _).mp (relation v).2.1
    have seg : List.range b = List.range a ++ List.range' a (b-a) := by
      simpa only [List.range_eq_range',Nat.zero_add,Nat.add_sub_of_le le] using
        (List.range'_append_1 (s:=0) (m:=a) (n:=b-a)).symm
    rw [seg,List.filterMap_append,ih (by omega),List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,idx]
    apply congrArg (fun zs => (List.range k).flatMap (fun r => (positions p.hints r).map (hWord i r)) ++ zs)
    unfold indices MLDSA.Lemmas.Parametric.Hints.segment
    rw [List.map_map]
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro j hj
    obtain ⟨z,hz,eq⟩ := List.mem_range'.mp hj
    have mem : a ≤ j ∧ j < a+(b-a) := by change z < b-a at hz; change j = a+1*z at eq; omega
    have r := active_interval x j k hk bd mem.1 (show j < b by omega)
    rw [h.hd_event j (by omega),ite_eq_left r.1,r.2,Function.comp_apply]

theorem hint_events (h : Layout g i x p d) : events g i .hd = events g i .rd := by
  obtain ⟨_,v⟩ := h.values
  have bd := ((Hints.he_ok _).mp (relation v).2.1).2.2.2
  let n := MLDSA.Lemmas.Parametric.Hints.endpoint 80 (hintPart x) 4
  have eq : n = Hints.count (hintPart x) 3 := by simp only [n,MLDSA.Lemmas.Parametric.Hints.endpoint,Hints.count,Hints.endpoint,ω]
  have lt : n ≤ 128 := by rw [eq]; exact le_trans bd (by decide)
  unfold events
  rw [show PhysicalProducts.Table.hd.size = 128 from rfl,truncate 128 n lt _ ?_,
    h.hd_prefix 4 le_rfl,show PhysicalProducts.Table.rd.size = 4*256 from rfl,blocks,← fin_range 4,
    List.flatMap_map]
  · exact List.flatMap_congr fun r _ => (h.rd_events r).symm
  intro j hj _
  by_cases active : j < 80
  · rw [h.hd_event _ active,ite_eq_right (Nat.not_lt.mpr (show Hints.count (hintPart x) 3 ≤ j by rw [←eq]; exact hj))]
  · simp [PhysicalProducts.emit,PhysicalProducts.Table.mask,active]

end Layout

end MldsaGkr.Prover.Pack
