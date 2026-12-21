import MldsaGkr.Rows.Keys
import MldsaGkr.Rows.Samplers
import MldsaGkr.Rows.Sparse

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec

def sampleIndex {B : Type} (col : Nat → B) : Circuit B :=
  .ret ([],[("J", wires col 0 8), ("s",[col 8]), ("cj",wires col 9 2)])

def samplerOutput {B : Type} (col : Nat → B) : Circuit B :=
  .ret ([],[("v",wires col 0 23)])

theorem shared_index (sj own : Nat → Bool) :
    (sampleIndex sj).accepts [] (fun ps =>
      port "J" ps = bits (index sj).val 8 ∧ port "s" ps = [sj 8] ∧ port "cj" ps = [(claim sj).1,(claim sj).2]) ∧
    wires (shared 11 sj own) 0 11 = wires sj 0 11 := by
  exact ⟨⟨[],_,rfl,by simp,word_bits sj 0 8,rfl,rfl⟩,rfl⟩

-- A live output must have a selected preimage. This is the local consequence of matching keys.
theorem output_range (dst src : Nat → Bool)
    (ok : (MatrixAccept src).accepts (wires src 32 33) (fun _ => True))
    (on : port "em" ((MatrixAccept src).read src 32).2 = [true])
    (matchValue : word dst 0 23 = word src 0 23) :
    (samplerOutput dst).accepts [] (fun ps => port "v" ps = bits (word dst 0 23) 23) ∧
      word dst 0 23 < q ∧ word src 23 9 < 256 ∧ (word dst 0 23 : Zq).val = word dst 0 23 := by
  rw [(matrix_ports src ok).1] at on
  simp only [List.cons.injEq, decide_eq_true_eq, and_true] at on
  have lt := matchValue.trans_lt on.1
  exact ⟨⟨[],_,rfl,by simp,word_bits ..⟩,lt,on.2,by rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt]⟩

theorem index_range (p : Params) (hp : Wide p) (sj src : Nat → Bool)
    (ok : (challenge p src).accepts (wires src 14 (rankWidth p)) (fun _ => True))
    (bound : word src 8 6 ≤ p.τ)
    (on : port "eff" ((challenge p src).read src 14).2 = [true])
    (matchValue : (index sj).val = word src 0 8) :
    word src 8 6 < p.τ ∧ (index sj).val ≤ 256-p.τ+word src 8 6 ∧ 256-p.τ+word src 8 6 < 256 := by
  rw [(challenge_ports p hp src ok bound).1] at on
  simp only [List.cons.injEq, eligible, decide_eq_true_eq, and_true] at on
  have ht : p.τ ≤ 256 := by rcases hp with rfl | rfl <;> decide
  omega

def factors {R : Type} [One R] (p : Params) (i : Nat) (em eff active h : Bool) (values : List R) :=
  ((masks p).zip ((selectors em eff active h).zip values)).map fun x =>
    leaf x.1 i (fun _ => x.2.1) (fun _ => x.2.2)

theorem six_factors {R : Type} [One R] (p : Params) (hp : Wide p) (i : Nat)
    (em eff active h : Bool) (a b c d e f : R) :
    factors p i em eff active h [a,b,c,d,e,f] =
      [if i/512 < p.k*p.l ∧ i%512 < 336 ∧ em then a else 1,
       if i < 264 ∧ eff then b else 1, if i < p.ω ∧ active then c else 1,
       if i/256 < p.k*p.l then d else 1, if i < p.τ then e else 1,
       if i/256 < p.k ∧ h then f else 1] := by
  have out := (blocks (p.k*p.l) 256 i (by decide)).symm
  have rd := (blocks p.k 256 i (by decide)).symm
  simp only [out,rd]
  have masks' := mask_values p hp i
  simp only [masks, List.map_cons, List.map_nil, List.cons.injEq] at masks'
  obtain ⟨ma,mb,mc,md,me,mf,_⟩ := masks'
  simp only [factors, masks, selectors, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons,List.map_nil,leaf,ma,mb,mc,md,me,mf,live,decide_eq_true_eq,↓reduceIte,
    ite_and]

end MldsaGkr.Rows.Parametric
