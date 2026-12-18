import MldsaGkr.Proof.Opening.Entry

namespace MldsaGkr.Proof.Opening

variable {β : Type}

variable {α : Type}

open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Whir.Sound

/-- Each authenticated opening advances the WHIR level by one. -/
def queryCount (l : List Ev) : Nat := (l.map EvOp).count .query

/-- A WHIR commitment precedes the out-of-domain challenge. Its price key
distinguishes it from an ordinary scalar read. Only query work (17) is used. -/
def priceKey : Op → Nat
  | .commit .. => 1
  | .work b => b
  | _ => 0

def priceClass (l : List Ev) := (l.getLast?.map (fun e => priceKey (EvOp e))).getD 0

theorem priceClass_append {l r : List Ev} (h : r ≠ []) : priceClass (l++r) = priceClass r := by
  cases r with
  | nil => contradiction
  | cons => simp only [priceClass,List.getLast?_append_cons]

structure Priced {P : VerifierProgram α} {Pre Post ε L T} (cap : Nat → Nat → ENNReal) (i : Nat)
    (S : Spec P Pre Post ε L T) : Prop where
  bound : ∀ {h l}, P.Reach h l → l ≠ [] → EndsMove l → S.D h l →
    S.V h l ≤ cap (i + queryCount l) (priceClass l)

namespace Priced

variable {cap : Nat → Nat → ENNReal} {i : Nat} {P : VerifierProgram α} {Pre Post ε L T}
    {S : Spec P Pre Post ε L T}

theorem mono (hs : Priced cap i S) {Pre' Post' ε' L' T'} {a b c d e} :
    Priced cap i (S.mono (Pre' := Pre') (Post' := Post') (εmax' := ε') (L' := L') (T' := T') a b c d e) := ⟨hs.bound⟩

theorem congr {P' : VerifierProgram α} {e : P = P'} (hs : Priced cap i S) :
    Priced cap i (Spec.congr e S) := by cases e; exact hs

theorem dead {Post : α → List Ev → Prop} :
    Priced cap i (Spec.dead (p := P) (Post := Post) (εmax := ε) (L := L) (T := T)) :=
  ⟨fun _ _ _ hd => hd.elim⟩

theorem noMove (hn : ∀ {h l q}, P.Reach h l → P.after l = some q → ¬ q.IsMove) :
    Priced cap i S := by
  constructor
  intro h l hl hne hm
  cases hl with
  | nil => exact False.elim (hne rfl)
  | read _ hr ha | grind hr ha | commit _ hr ha _ => exact False.elim (hn hr ha trivial)
  | sample | query => simp [EndsMove] at hm

theorem ofNoMove {hn he h} :
    Priced cap i (Spec.ofNoMove (p := P) (Pre := Pre) (Post := Post) (εmax := ε) (T := T) (e := L) hn he h) :=
  noMove hn

-- Split the trace once. The caller supplies the charge after the prefix returns.
theorem bind_bound {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {cost : List Ev → ENNReal}
    (hs : ∀ {h l}, P.Reach h l → l ≠ [] → EndsMove l → S.D h l → S.V h l ≤ cost l)
    (hf : ∀ {a l₁ h l₂}, P.after l₁ = some (.ret a) → (f a).Reach h l₂ →
      l₂ ≠ [] → EndsMove l₂ → (F a).D h l₂ → (F a).V h l₂ ≤ cost (l₁ ++ l₂))
    {h l} (hl : (P.bind f).Reach h l) (hne : l ≠ []) (hm : EndsMove l)
    (hd : (S.bind F).D h l) : (S.bind F).V h l ≤ cost l := by
  change Spec.bindV S F h l ≤ _
  rcases reach_bind_pos hl with ⟨hn, hr, _⟩ | ⟨a, l₁, l₂, he, rfl, h1, ha, h2, _⟩
  · rw [Spec.bindV_none hn]
    exact hs hr hne hm ((Spec.bindD_none hn).mp hd)
  · by_cases hn : l₂ = []
    · subst l₂
      simp only [List.append_nil] at *
      exact (Spec.bindV_le_at_ret h1 ha).trans (hs h1 hne hm (((Spec.bindD_some he).mp hd).1 rfl))
    · rw [Spec.bindV_after he hn]
      exact hf ha h2 hn ((endsMove_append hn).mp hm) ((Spec.bindD_after he hn).mp hd)

theorem bind {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    (hs : Priced cap i S)
    (hf : ∀ {a l}, P.after l = some (.ret a) → Priced cap (i + queryCount l) (F a)) :
    Priced cap i (S.bind F) := by
  refine ⟨bind_bound (cost := fun l => cap (i + queryCount l) (priceClass l)) hs.bound ?_⟩
  intro a l₁ h l₂ ha hr hn hm hd
  rw [priceClass_append hn]
  simpa only [queryCount, List.map_append, List.count_append, Nat.add_assoc] using
    (hf ha).bound hr hn hm hd

theorem returnCount {Q : α → Prop} {ops : List Op} (fit : Fits Q ops P) {l a} (ha : P.after l = some (.ret a)) :
    queryCount l = ops.count .query := by
  obtain ⟨t, ht, hf⟩ := fit.history ha
  cases hf
  simp only [List.append_nil] at ht
  simp only [queryCount, ht]

theorem bindFit {f : α → VerifierProgram β} {Q T'} {F : ∀ a, Spec (f a) (Post a) Q ε T T'}
    {ops : List Op} {j : Nat} {R : α → Prop} (fit : Fits R ops P) (hj : i + ops.count .query = j)
    (hs : Priced cap i S) (hf : ∀ a, Priced cap j (F a)) : Priced cap i (S.bind' F) :=
  hs.bind fun ha => by rw [returnCount fit ha, hj]; exact hf _

local macro "leafReach%" n:ident : term => pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
  `LeanVM.Protocol.Compile.SpecRules.Leaves (`LeanVM.Protocol.Compile.Spec ++ n.getId)

theorem read {pr : List Ev → Prop} {post : E → List Ev → Prop} {h hT} (hc : T ≤ cap i 0) :
    Priced cap i (Spec.readE (Pre:=pr) (Post:=post) (εmax:=ε) (T:=T) h hT) := by
  classical
  constructor
  intro base l hr ne _ hd
  obtain ⟨x,rfl⟩ := ((leafReach% reach_readE) hr).resolve_left ne
  change (if post x _ then min 1 T else 1) ≤ _
  split
  · exact (min_le_right ..).trans hc
  · contradiction

theorem commit {pr : List Ev → Prop} {post : Unit → List Ev → Prop} {ht w r h hT}
    (hc : T ≤ cap i 1) :
    Priced cap i (Spec.commitP (Pre:=pr) (Post:=post) (εmax:=ε) (T:=T) ht w r h hT) := by
  classical
  constructor
  intro base l hr ne _ hd
  obtain ⟨word,_,rfl⟩ := ((leafReach% reach_commitP) hr).resolve_left ne
  change (if post () _ then min 1 T else 1) ≤ _
  split
  · exact (min_le_right ..).trans hc
  · contradiction

theorem grind {pr : List Ev → Prop} {post : Unit → List Ev → Prop} {b : Nat} {hb h hT}
    (hc : T ≤ cap i b) :
    Priced cap i (Spec.grindPos (Pre:=pr) (Post:=post) (εmax:=ε) (T:=T) (b:=b) hb h hT) := by
  classical
  cases b with
  | zero => exact False.elim (hb rfl)
  | succ b =>
    constructor
    intro base l hr ne _ hd
    change (VerifierProgram.grind (b+1) (.ret ())).Reach base l at hr
    obtain rfl := ((leafReach% reach_grindNode) hr).resolve_left ne
    change (if post () _ then min 1 T else 1) ≤ _
    split
    · exact (min_le_right ..).trans hc
    · contradiction

theorem reads {I : CInv} {hT : T ≤ ε} (hc : T ≤ cap i 0) (n : Nat) :
    Priced cap i (readNInv I hT n) := by
  induction n with
  | zero => exact noMove (NoMoves.ret _).noMove
  | succ n ih =>
    rw [readNInv]
    apply mono
    apply bindFit Fits.scalar (j := i) (by simp) (read hc)
    intro x
    exact ih.bind fun _ => noMove (NoMoves.ret _).noMove

end Priced
end MldsaGkr.Proof.Opening
