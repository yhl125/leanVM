import InnerProver.Sponge.Keep

namespace MldsaGkr.Prover.Sponge
open Inputs Values Bridge Bridge.StatementTree

def seed (x : Signed) (e : Nat) :=
  x.pk.toArray.extract 0 32 ++ #[(e%4).toUInt8,(e/4).toUInt8]

def challenge (x : Signed) := x.sig.toArray.extract 0 32

def Clean (w : Words) :=
  w.size = 43026 ∧ ∀ j, 8192 ≤ j → j < 43026 → rd w j = 0

theorem Clean.wide {w : Words} (c : Clean w) : Wide w := by rw [Wide,c.1]; decide

theorem Clean.next {w : Words} (c : Clean w) {e : Nat} (he : e < 22) (a : Wire) :
    Clean (call w e a).1 := by
  refine ⟨(call_size ..).trans c.1,fun j hj hi => ?_⟩
  rw [call_other _ _ (fun h => (Nat.not_lt_of_le hj) (touch_lt he h)),c.2 _ hj hi]

structure Matrix (x : Signed) (k : Nat) (w : Words) : Prop where
  clean : Clean w
  put : ∀ e < k, ∃ u, Wide u ∧ On e (rd w) (rd (call u e (seed x e)).1)

private theorem matrix {x : Signed} {w : Words} {m c : Poly}
    (h : matrixSamples (Array.replicate 43026 0) ((pk x).extract 0 32) = some (w,m,c)) :
    Matrix x 16 w := by
  rw [matrix_fold] at h
  apply afterLoop (fun k a => Matrix x k a.1) _ _ h
  · refine ⟨⟨Array.size_replicate,?_⟩,fun _ he => (Nat.not_lt_zero _ he).elim⟩
    intro j _ hj
    simp [rd,getElem!_pos,hj]
  intro i v y prev step
  unfold matrixStep at step
  generalize eo : sponge _ _ _ _ _ = o at step
  obtain ⟨ws,v'⟩ := o
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp step
  have hw : y.1 = (call v.1 i.val (seed x i.val)).1 := by
    have hs : start i.val = 0 := by rw [start,ite_eq_left (by omega)]
    have hc : count i.val = 6 := by rw [count,ite_eq_left i.isLt]
    rw [← Option.some.inj eq,call,hs,hc,seed,← show (pk x).data = x.pk.toArray from rfl,
      ← ByteArray.data_extract,eo]
  rw [hw]
  refine ⟨prev.clean.next (by omega) _,?_⟩
  intro e he
  by_cases same : e = i.val
  · subst e
    exact ⟨_,prev.clean.wide,fun _ _ => rfl⟩
  obtain ⟨u,hu,p⟩ := prev.put e (by omega)
  exact ⟨u,hu,(on_later (by omega) (by omega) same _ _).trans p⟩

def muInput (x : Signed) (tr : Wire) := tr.extract 0 64 ++ #[0,0] ++ x.msg.toArray
def checkInput (mu d : Wire) := mu.extract 0 64 ++ d

def ball (w : Words) (x : Signed) := call w 19 (challenge x)
def tr (w : Words) (x : Signed) := call (ball w x).1 16 x.pk.toArray
def mu (w : Words) (x : Signed) := call (tr w x).1 17 (muInput x (tr w x).2)
def check (w : Words) (x : Signed) (d : Wire) := call (mu w x).1 18 (checkInput (mu w x).2 d)

theorem checked_clean {w : Words} {x : Signed} (d : Wire) (h : Matrix x 16 w) :
    Clean (check w x d).1 :=
  (((h.clean.next (e:=19) (by decide) (challenge x)).next (e:=16) (by decide) x.pk.toArray).next
    (e:=17) (by decide) (muInput x (tr w x).2)).next (e:=18) (by decide) _

private def done (d : Decoded) (m c : Poly) (b : Words × Wire)
    (r : Poly) (cells : Array MLDSA.Spec.IntPoly) (st : Work) (digits : Wire)
    (v : Words × Wire) : Option (Words × Position) := do
  let (w,bytes) := v
  guard (bytes.extract 0 32 == d.challenge.data)
  return (w,⟨d.z,d.hints,m,c,b.2,r,cells,st.1,st.2,digits⟩)

private theorem finish_done (x : Signed) (d : Decoded) (m c : Poly) (b : Words × Wire)
    (r : Poly) (cells : Array MLDSA.Spec.IntPoly) (st : Work) :
    finish x d m c b r cells st =
      let digits := (MLDSA.Spec.w1Encode (high d.hints st.1)).data
      done d m c b r cells st digits (hashChain b.1 x digits) := by
  rfl

-- Recover the exact sponge updates and the last equality guard, also on padding.
theorem position_trace {x : Signed} {ws : Words} {p : Position}
    (h : position x = some (ws,p)) :
    Lengths 4 (p.transforms,p.quotients) ∧ p.digits.size = 768 ∧
    ∃ w, Matrix x 16 w ∧ ws = (check w x p.digits).1 ∧
      (check w x p.digits).2.extract 0 32 = challenge x := by
  rw [position_eq] at h
  unfold positionModel at h
  obtain ⟨t,hpk,_⟩ := pkDecode_shape (pk x) x.pk.size_toArray
  simp only [hpk, Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨⟨ch,z,hints⟩,sigEq,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,_,_⟩ := (sigDecode_shape (sig x) x.sig.size_toArray _ _ _).mp sigEq
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨w,m,c⟩,hm,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  generalize eb : sponge _ _ _ _ _ = b at h
  obtain ⟨u',bytes'⟩ := b
  obtain ⟨⟨r,cells⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  let d : Decoded := ⟨(pk x).extract 0 32,t,(sig x).extract 0 32,z,hints⟩
  have len := lengths d m cells s u hs hu
  rw [finish_done] at h
  let digits := (MLDSA.Spec.w1Encode (high hints u.1)).data
  change done d m c (u',bytes') r cells u digits (hashChain u' x digits) = some (ws,p) at h
  generalize ec : hashChain u' x digits = z' at h
  obtain ⟨w',v'⟩ := z'
  unfold done at h
  obtain ⟨_,hg,ret⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ret)
  have e := eq_of_beq (guard_true hg)
  have eb' : ball w x = (u',bytes') := by
    simp only [ByteArray.data_extract] at eb
    exact eb
  refine ⟨len,digits_size (high hints u.1),w,matrix hm,?_,?_⟩
  · change w' = (hashChain (ball w x).1 x digits).1
    rw [eb',ec]
  · change (hashChain (ball w x).1 x digits).2.extract 0 32 = challenge x
    change v'.extract 0 32 = ((sig x).extract 0 32).data at e
    rw [eb',ec,← show ((sig x).extract 0 32).data = challenge x by rw [ByteArray.data_extract]; rfl]
    exact e

structure Packed (x : Signed) (v : Words) : Prop where
  size : v.size = 43026
  data : ∃ w d, Matrix x 16 w ∧ d.size = 768 ∧ (check w x d).2.extract 0 32 = challenge x ∧
    Keeps (fields (check w x d).1 x d) v

theorem packed {x : Signed} {v : Words} (h : pack x = some v) : Packed x v := by
  obtain ⟨ws,p,hp,k⟩ := pack_keep h
  obtain ⟨hl,hd,w,mat,rfl,guardEq⟩ := position_trace hp
  exact ⟨(k hl).1.trans ((fields_size ..).trans (checked_clean _ mat).1),w,_,mat,hd,guardEq,k hl⟩

end MldsaGkr.Prover.Sponge
