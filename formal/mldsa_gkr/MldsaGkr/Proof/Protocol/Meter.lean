import MldsaGkr.Proof.Opening.LevelPrices
import MldsaGkr.Proof.Protocol.Assemble

namespace MldsaGkr.Proof.Protocol

variable {β : Type}

variable {α : Type}
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound (RetOK)
open scoped ENNReal Classical
noncomputable section

/-- An upper bound after each prover move, indexed by its local event offset. -/
structure Meter {P : VerifierProgram α} {Pre Post ε L T} (S : Spec P Pre Post ε L T) (cap : Nat → ℝ≥0∞) : Prop where
  bound : ∀ {h l}, P.Reach h l → l ≠ [] → EndsMove l → S.D h l → S.V h l ≤ cap (l.length-1)

namespace Meter
variable {P : VerifierProgram α} {Pre Post ε L T} {S : Spec P Pre Post ε L T}
variable {cap : Nat → ℝ≥0∞}

theorem mono {Pre' Post' ε' L' T'} {a b c d e} (h : Meter S cap) :
    Meter (S.mono (Pre' := Pre') (Post' := Post') (εmax' := ε') (L' := L') (T' := T') a b c d e) cap := ⟨h.bound⟩

theorem congr {P' : VerifierProgram α} {eq : P=P'} (h : Meter S cap) : Meter (S.congr eq) cap := by
  subst P'; exact h

theorem frame {R stable} (h : Meter S cap) : Meter (S.frame R stable) cap := by
  constructor
  intro base l hr ne endm hd
  change (if R base then S.V base l else 1) ≤ _
  rw [ite_eq_left hd.1]
  exact h.bound hr ne endm hd.2

theorem retOK {Q : α → Prop} {ok : RetOK Q P} (h : Meter S cap) : Meter (withReturn S ok) cap := ⟨h.bound⟩

theorem anchored {base Q tr} (h : Meter S cap) : Meter (Opening.atStart (Q:=Q) base S tr) cap := by
  constructor
  intro start l hr ne endm hd
  change (if start=base then S.V start l else 1) ≤ _
  rw [ite_eq_left hd.2]
  exact h.bound hr ne endm hd.1

theorem casesPre {ι : Type} {pre : ι → List Ev → Prop} {F : ∀ i, Spec P (pre i) Post ε L T}
    (hf : ∀ i, Meter (F i) cap) : Meter (Spec.exPre F) cap := by
  classical
  constructor
  intro h l hr hn hm hd
  unfold Spec.exPre at hd ⊢
  dsimp only at hd ⊢
  by_cases ok : ∃ i, pre i h
  · simp only [dite_eq_left ok] at hd ⊢
    exact (hf _).bound hr hn hm hd
  · simp [ok] at hd

theorem dead : Meter (Spec.dead (p:=P) (Post:=Post) (εmax:=ε) (L:=L) (T:=T)) cap := ⟨fun _ _ _ hd => hd.elim⟩

theorem noMove (hn : ∀ {h l q}, P.Reach h l → P.after l=some q → ¬q.IsMove) : Meter S cap :=
  ⟨fun hr ne hm hd => (Opening.Priced.noMove (S:=S) (i:=0) (cap:=fun _ _ => cap _) hn).bound hr ne hm hd⟩

theorem noMoves (hn : LeanVM.Protocol.Whir.Sound.NoMoves P) : Meter S cap := noMove hn.noMove

theorem bind {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    (hs : Meter S cap)
    (hf : ∀ {a l}, P.after l=some (.ret a) → Meter (F a) (fun i => cap (l.length+i))) :
    Meter (S.bind F) cap := by
  refine ⟨Opening.Priced.bind_bound (cost := fun l => cap (l.length-1)) hs.bound ?_⟩
  intro a l₁ h l₂ ha hr hn hm hd
  have pos := List.length_pos_iff.mpr hn
  simpa only [List.length_append,Nat.add_sub_assoc pos] using (hf ha).bound hr hn hm hd

abbrev Rate (S : Spec P Pre Post ε L T) (n : Nat) := Meter S (fun _ => rawError n)
abbrev Bill (S : Spec P Pre Post ε L T) (cost : List Nat) := Meter S (fun i => rawError (cost.getD i 0))

theorem uniform {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {n : Nat} (hs : Rate S n) (hf : ∀ {a l}, P.after l=some (.ret a) → Rate (F a) n) :
    Rate (S.bind F) n := hs.bind hf

theorem length_fit {Q ops} (fit : Fits Q ops P) {l q} (ha : P.after l=some q) : l.length ≤ ops.length := by
  obtain ⟨t,eq,_⟩ := fit.history ha
  simp [←eq]

theorem ret_length {Q ops} (fit : Fits Q ops P) {l a} (ha : P.after l=some (.ret a)) :
    l.length = ops.length := by
  obtain ⟨t,eq,done⟩ := fit.history ha
  cases done
  simpa using congrArg List.length eq

theorem rate_bill {Q ops n} (fit : Fits Q ops P) (h : Rate S n) : Bill S (List.replicate ops.length n) := by
  constructor
  intro h₀ l hr ne hm hd
  obtain ⟨q,ha⟩ := hr.after_isSome
  have bound := length_fit fit ha
  have pos := List.length_pos_iff.mpr ne
  simpa [List.getD_eq_getElem?_getD,show l.length-1<ops.length by lia] using h.bound hr ne hm hd

theorem seq {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {xs ys : List Nat} {R ops} (fit : Fits R ops P) (len : xs.length=ops.length)
    (hs : Bill S xs) (hf : ∀ a, R a → Bill (F a) ys) : Bill (S.bind F) (xs++ys) := by
  apply bind
  · constructor
    intro h l hr ne hm hd
    obtain ⟨q,hq⟩ := hr.after_isSome
    have end_ := length_fit fit hq
    have pos := List.length_pos_iff.mpr ne
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by lia : l.length-1<xs.length)] using hs.bound hr ne hm hd
  · intro a l ha
    have align := (ret_length fit ha).trans len.symm
    simpa only [Bill,align,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left] using hf a (fits_returns fit _ _ ha)

theorem read {post : E → List Ev → Prop} {pr : List Ev → Prop} {h hT} (n : Nat)
    (le : T ≤ rawError n) : Rate (Spec.readE (Pre:=pr) (Post:=post) (εmax:=ε) (T:=T) h hT) n := by
  exact ⟨(Opening.Priced.read (h:=h) (hT:=hT) (i:=0) (cap:=fun _ _ => rawError n) le).bound⟩

theorem grind {pr : List Ev → Prop} {post : Unit → List Ev → Prop} {b} {hb h hT}
    (n : Nat) (le : T ≤ rawError n) : Rate (Spec.grindPos (Pre:=pr) (Post:=post)
      (εmax:=ε) (T:=T) (b:=b) hb h hT) n := by
  exact ⟨(Opening.Priced.grind (hb:=hb) (h:=h) (hT:=hT) (i:=0)
    (cap:=fun _ _ => rawError n) le).bound⟩

theorem runReads (pr : List Ev → Prop) (stable : ∀ h x, pr h → pr (h++[Ev.read x]))
    (hT : T≤ε) (k n : Nat) (le : T≤rawError k) : Rate (readNSpec pr stable hT n) k := by
  induction n with
  | zero => exact noMoves (.ret _)
  | succ n ih =>
    rw [readNSpec]
    apply mono
    apply uniform (read _ le)
    intro x l _
    exact uniform ih fun _ => noMoves (.ret _)

theorem runReadsSucc (pr : List Ev → Prop) (stable : ∀ h x, pr h → pr (h++[Ev.read x]))
    (hT : T≤ε) (k n : Nat) (le : T≤rawError k) : Rate (readNSuccSpec pr stable hT n) k := by
  unfold readNSuccSpec
  apply uniform (read _ le)
  intro x l _
  exact uniform (runReads _ _ _ _ _ le) fun _ => noMoves (.ret _)

theorem allBill {xs : List Nat} (h : ∀ i, Meter S (fun _ => rawError (xs.getD i 0))) : Bill S xs :=
  ⟨fun hr ne hm hd => (h _).bound hr ne hm hd⟩

theorem noTail {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    (hs : Meter S cap) (hn : ∀ a, LeanVM.Protocol.Whir.Sound.NoMoves (f a)) : Meter (S.bind F) cap :=
  hs.bind fun {a} {_} _ => noMoves (hn a)

theorem skipPrefix {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {R} (fit : Fits R [] P) (hf : ∀ a, R a → Meter (F a) cap) : Meter (S.bind F) cap := by
  apply bind
  · constructor
    intro h l hr ne
    obtain ⟨q,e⟩ := hr.after_isSome
    exact False.elim (ne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (length_fit fit e))))
  · intro a l e
    simpa only [ret_length fit e,List.length_nil,Nat.zero_add] using hf a (fits_returns fit _ _ e)

theorem cast {p' : VerifierProgram α} {e : p'=P}
    {et : Spec p' Pre Post ε L T = Spec P Pre Post ε L T} (h : Meter S cap) :
    Meter (Eq.mpr et S) cap := by subst p'; exact h


open LeanVM.Protocol.Whir.Sound
theorem prefixRate {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {ys : List Nat} {R ops n} (fit : Fits R ops P) (hs : Rate S n)
    (hf : ∀ a, R a → Bill (F a) ys) : Bill (S.bind F) (List.replicate ops.length n++ys) :=
  seq fit (by simp) (rate_bill fit hs) hf

theorem prefixFree {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {ys : List Nat} {R ops} (fit : Fits R ops P) (hn : NoMoves P)
    (hf : ∀ a, R a → Bill (F a) ys) : Bill (S.bind F) (List.replicate ops.length 0++ys) :=
  prefixRate fit (noMoves hn) hf

theorem preRead {pr : List Ev → Prop} {post : E → List Ev → Prop} {h hT}
    {f : E → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (post a) Q ε T T'}
    {ys n} (le : T ≤ rawError n) (hf : ∀ x, Bill (F x) ys) :
    Bill ((Spec.readE (Pre:=pr) h hT).bind F) (n::ys) :=
  prefixRate Fits.scalar (read n le) (fun x _ => hf x)

theorem preSample {post : E → List Ev → Prop} {S : Spec sampleChallenge Pre post ε L T}
    {f : E → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (post a) Q ε T T'}
    {ys} (hf : ∀ x, Bill (F x) ys) : Bill (S.bind F) (0::ys) :=
  prefixFree Fits.sample noMoves_sampleE (fun x _ => hf x)

theorem preWork {pr : List Ev → Prop} {post : Unit → List Ev → Prop} {b} {hb : b≠0} {h hT}
    {f : Unit → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (post a) Q ε T T'}
    {ys n} (le : T ≤ rawError n) (hf : ∀ x, Bill (F x) ys) :
    Bill ((Spec.grindPos (Pre:=pr) hb h hT).bind F) (n::ys) := by
  simpa only [Fits.workOps,hb,ite_false,List.length_singleton,List.replicate_one,List.singleton_append] using
    prefixRate (Fits.grind b) (grind n le) (fun x _ => hf x)

theorem preCheck {flag : Prop} [Decidable flag] {post : Unit → List Ev → Prop} {S : Spec (require flag) Pre post ε L T}
    {f : Unit → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (post a) Q ε T T'}
    (hf : ∀ a, flag → Meter (F a) cap) : Meter (S.bind F) cap := skipPrefix (Fits.check flag) hf

end Meter
end
end MldsaGkr.Proof.Protocol
