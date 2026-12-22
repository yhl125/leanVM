import InnerProver.Sponge.Position

namespace MldsaGkr.Prover.Sponge
open Inputs Bridge.StatementTree

def stream (r : Nat → UInt64) (e : Nat) : Wire :=
  Array.ofFn (n:=rate e) fun j => Bridge.SignatureHash.laneByte (term r e) j.val

structure Local (r : Nat → UInt64) (x : Signed) (d : Wire) : Prop where
  raw : Raw r x d
  len : d.size = 768
  matrix : ∀ e < 16, Stored r e (seed x e)
  ball : Stored r 19 (challenge x)
  tr : Stored r 16 x.pk.toArray
  mu : Stored r 17 (muInput x (stream r 16))
  check : Stored r 18 (checkInput (stream r 17) d)
  equal : (stream r 18).extract 0 32 = challenge x

@[simp] theorem stream_size (r : Nat → UInt64) (e : Nat) : (stream r e).size = rate e :=
  Array.size_ofFn

theorem mu_size (x : Signed) (r : Nat → UInt64) : (muInput x (stream r 16)).size = 98 := by
  simp only [muInput,Array.size_append,Vector.size_toArray,Array.size_extract,stream_size]; rfl

theorem check_size {d : Wire} (r : Nat → UInt64) (h : d.size = 768) :
    (checkInput (stream r 17) d).size = 832 := by
  simp only [checkInput,Array.size_append,Array.size_extract,stream_size,h]; rfl

private theorem local_of_kept {x : Signed} {w v : Words} {d : Wire} {r : Nat → UInt64}
    (h : Matrix x 16 w) (hd : d.size = 768) (guardEq : (check w x d).2.extract 0 32 = challenge x)
    (kept : Keeps (fields (check w x d).1 x d) v)
    (post : ∀ j, Reserved j → (∀ e, 20 ≤ e → e < 22 → ¬Touch e j) → r j = rd v j) :
    Local r x d := by
  have high (k : Nat) (lo : 8192 ≤ k) (hk : Reserved k) :
      r k = rd (fields (check w x d).1 x d) k :=
    (post k hk (fun _ _ he t => (Nat.not_lt_of_le lo) (touch_lt he t))).trans (kept.2 k hk)
  have c := checked_clean d h
  have actual := fields_raw c.1 c.2 x d hd high
  have onCheck (e : Nat) (he : e < 20) : On e r (rd (check w x d).1) := by
    intro j hj
    have ht := touch_lt (show e < 22 by omega) hj
    have rr : Reserved j := .inl (by omega)
    rw [post j rr (fun _ lo hi => disjoint (by omega) hi (by omega) hj),kept.2 _ rr,fields_low _ _ _ _ ht]
  have onMu (e : Nat) (he : e < 20) (ne : e ≠ 18) : On e r (rd (mu w x).1) :=
    (onCheck e he).trans (on_later (by omega) (by decide) ne _ _)
  have onTr (e : Nat) (he : e < 20) (ne : e ≠ 18) (ne' : e ≠ 17) : On e r (rd (tr w x).1) :=
    (onMu e he ne).trans (on_later (by omega) (by decide) ne' _ _)
  have onBall (e : Nat) (he : e < 16 ∨ e = 19) : On e r (rd (ball w x).1) :=
    (onTr e (by omega) (by omega) (by omega)).trans
      (on_later (by omega) (by decide : 16 < 22) (by omega) _ _)
  have hw := h.clean.wide
  have bw : Wide (ball w x).1 := call_wide hw _ _
  have tw : Wide (tr w x).1 := call_wide bw _ _
  have mw : Wide (mu w x).1 := call_wide tw _ _
  have htr := onTr 16 (by decide) (by decide) (by decide)
  have hmu := onMu 17 (by decide) (by decide)
  have hc := onCheck 18 (by decide)
  have et : (tr w x).2 = stream r 16 :=
    emitted bw (by decide : 16 < 22) (a:=x.pk.toArray) htr (by rw [blocks,Vector.size_toArray];rfl)
  have em : (mu w x).2 = stream r 17 :=
    emitted tw (by decide : 17 < 22) (a:=muInput x (tr w x).2) hmu (by rw [blocks,et,mu_size];rfl)
  have ec : (check w x d).2 = stream r 18 :=
    emitted mw (by decide : 18 < 22) (a:=checkInput (mu w x).2 d) hc (by rw [blocks,em,check_size r hd];rfl)
  refine ⟨actual,hd,?_,stored hw (by decide) (onBall 19 (.inr rfl)),stored bw (by decide) htr,
    ?_,?_,by rw [← ec];exact guardEq⟩
  · intro e he
    obtain ⟨u,wide,get⟩ := h.put e he
    exact stored wide (by omega) (((onBall e (.inl he)).trans
      (on_later (by omega) (by decide : 19 < 22) (by omega) _ _)).trans get)
  · rw [← et]
    exact stored tw (by decide) hmu
  · rw [← em]
    exact stored mw (by decide) hc

theorem local_data {x : Signed} {v : Words} {r : Nat → UInt64} (hv : Packed x v)
    (post : ∀ j, Reserved j → (∀ e, 20 ≤ e → e < 22 → ¬Touch e j) → r j = rd v j) :
    ∃ d, Local r x d := by
  obtain ⟨_,d,h,hd,guardEq,kept⟩ := hv.data
  exact ⟨d,local_of_kept h hd guardEq kept post⟩

/-- Every valid capped record has all twenty local sponge traces, before table packing. -/
theorem record_sponge (x : Signed) (hv : valid x) (hc : capped x) :
    ∃ ws p, position x = some (ws,p) ∧ Local (rd (fields ws x p.digits)) x p.digits := by
  obtain ⟨ws,p,_,hp,_⟩ := Values.position_complete x hv hc
  obtain ⟨_,hd,w,mat,eq,guardEq⟩ := position_trace hp
  refine ⟨ws,p,hp,?_⟩
  rw [eq]
  exact local_of_kept mat hd guardEq (Keeps.refl _) (fun _ _ _ => rfl)

end MldsaGkr.Prover.Sponge
