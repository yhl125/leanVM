import MldsaGkr.Proof.Protocol.Meter
open Lean Elab Tactic Meta

private partial def meterHead (e : Expr) : Expr := Id.run do
  let e := e.consumeMData.headBeta.consumeMData
  if let .letE _ _ v b _ := e then return meterHead (b.instantiate1 v)
  if e.getAppFn.isConstOf ``id then
    let as := e.getAppArgs
    if as.size≥2 then return meterHead (mkAppN as[1]! (as.extract 2 as.size))
  return e

private def meterGoal : TacticM (Expr × Expr) := do
  let t := meterHead (← instantiateMVars (← getMainTarget))
  let args := t.getAppArgs
  let some s := args[args.size-2]? | throwError "expected a local price goal, got {t}"
  return (meterHead s, (← whnf t).getAppArgs.back!)

/-- Unfold the certificate named in a local price goal, including a private source definition. -/
elab "unfold_meter" : tactic => withMainContext do
  let (s, _) ← meterGoal
  let .const n _ := s.getAppFn | throwError "expected a named specification, got {s}"
  evalTactic (← `(tactic| unfold $(mkIdent n):ident))

namespace MldsaGkr.Proof.Protocol

variable {α : Type} {ι : Type*}
open LeanVM.Protocol.Compile
/-- Access a reference private construction by its declaring module and qualified name. -/
macro "pinSpec%" mod:ident n:ident : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore mod.getId n.getId)

macro "localSpec%" mod:ident n:ident : term => do
  let ns := `MldsaGkr.Proof.Protocol
  pure (mkIdent (mkPrivateNameCore (ns ++ mod.getId) (ns ++ n.getId)))

theorem Meter.optionCases {P : LeanVM.Protocol.Compile.VerifierProgram α} {Pre Post ε L T}
    {cap : Nat → ENNReal} {z : Option ι}
    {N : z=none → Spec P Pre Post ε L T} {F : ∀ a, z=some a → Spec P Pre Post ε L T}
    (hn : ∀ e, Meter (N e) cap) (hs : ∀ a e, Meter (F a e) cap) (t : Option ι) (e : z=t) :
    Meter ((Option.casesOn (motive:=fun t => z=t → Spec P Pre Post ε L T) t N F) e) cap := by
  cases t with
  | none => exact hn e
  | some a => exact hs a e

theorem Meter.zeroBill {α} {P : VerifierProgram α} {Pre Post ε L T} {S : Spec P Pre Post ε L T}
    (h : Meter.Rate S 0) (n : Nat) : Meter.Bill S (List.replicate n 0) := by
  apply Meter.allBill
  intro i
  by_cases hi : i<n <;> simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hi] using h

theorem Meter.castAcross {P P' : VerifierProgram α} {Pr Pr' Po Po' ε ε' L L' T T'}
    (S : Spec P Pr Po ε L T) (cap : Nat → ENNReal)
    (et : Spec P' Pr' Po' ε' L' T' = Spec P Pr Po ε L T)
    (p : P'=P) (a : Pr'=Pr) (b : Po'=Po) (c : ε'=ε) (d : L'=L) (e : T'=T)
    (h : Meter S cap) : Meter (Eq.mpr et S) cap := by
  subst_vars; exact h

theorem Meter.castForward {P P' : VerifierProgram α} {Pr Pr' Po Po' ε ε' L L' T T'}
    (S : Spec P Pr Po ε L T) (cap : Nat → ENNReal)
    (et : Spec P Pr Po ε L T = Spec P' Pr' Po' ε' L' T')
    (p : P=P') (a : Pr=Pr') (b : Po=Po') (c : ε=ε') (d : L=L') (e : T=T')
    (h : Meter S cap) : Meter (Eq.mp et S) cap := by
  subst_vars; exact h

/-- A rewrite of a specification type rewrites each of its indices by congruence. -/
private partial def indexEquality (idx : Nat) (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel=0 then throwError "price transport exceeded the depth of the equality proof"
  let e := e.consumeMData.headBeta.consumeMData
  let some (_,left,right) := (← whnf (← inferType e)).eq? | throwError "expected an equality at {e}"
  let some lhs := (meterHead left).getAppArgs[idx]? | throwError "missing source index {idx} at {left.getAppFn} in {e.getAppFn}"
  let some rhs := (meterHead right).getAppArgs[idx]? | throwError "missing target index {idx} at {right.getAppFn} in {e.getAppFn}"
  if ← withTransparency .reducible (isDefEq lhs rhs) then return ← mkEqRefl lhs
  let es := e.getAppArgs
  let .const n us := e.getAppFn | throwError "unsupported equality {e.getAppFn}"
  if n==``id then return ← indexEquality idx es.back! (fuel-1)
  if n==``Eq.symm then return ← mkEqSymm (← indexEquality idx es.back! (fuel-1))
  if n==``Eq.trans then
    return ← mkEqTrans (← indexEquality idx es[es.size-2]! (fuel-1)) (← indexEquality idx es.back! (fuel-1))
  if n==``congrArg then
    let f := es[es.size-2]!
    let dom := (← whnf (← inferType f)).bindingDomain!
    return ← withLocalDeclD `x dom fun x => do
      let body := meterHead (mkApp f x)
      unless body.getAppFn.isConstOf ``Spec do throwError "expected a specification family at {body.getAppFn}"
      let proj ← mkLambdaFVars #[x] body.getAppArgs[idx]!
      mkCongrArg proj es.back!
  if n==``Eq.rec || n==``Eq.ndrec then
    let motive := es[2]!
    let mt ← inferType motive
    let projected ← forallBoundedTelescope mt (some (if n==``Eq.rec then 2 else 1)) fun xs _ => do
      let body := meterHead (mkAppN motive xs)
      let some (_,x,y) := body.eq? | throwError "expected equality motive for {n}, got {body.getAppFn}"
      let some xj := (meterHead x).getAppArgs[idx]? | throwError "recursor source is {x} in {motive}"
      let some yj := (meterHead y).getAppArgs[idx]? | throwError "recursor target is {y} in {motive}"
      mkLambdaFVars xs (← mkEq xj yj)
    let base ← indexEquality idx es[3]! (fuel-1)
    return ← mkAppOptM n #[some es[0]!,some es[1]!,some projected,some base,some es[4]!,some es[5]!]
  let info ← getConstInfo n
  let some v := info.value? (allowOpaque:=true) | throwError "no rewrite body for {n}"
  indexEquality idx (mkAppN (v.instantiateLevelParams info.levelParams us) es) (fuel-1)

private def castGoals (project : Bool) : TacticM (List MVarId) := do
  let (s, cap) ← meterGoal
  let n := s.getAppFn.constName?
  unless n == some ``Eq.mpr || n == some ``Eq.mp do
    throwError "expected a specification cast, got {s.getAppFn}"
  let c := s.getAppArgs
  let pf := c[c.size-2]!
  let mut args := #[c.back!,cap,pf]
  if project then
    for idx in [1:7] do args := args.push (← indexEquality idx pf)
  let lem ← mkAppM (if n == some ``Eq.mpr then ``Meter.castAcross else ``Meter.castForward) args
  (← getMainGoal).apply lem

/-- Reuse the actual program and invariant equalities produced by the original specification's rewrite. -/
elab "meter_cast" : tactic => withMainContext do
  replaceMainGoal (← castGoals true)

/-- Leave the non-definitional index equalities of a cast as ordinary proof goals. -/
elab "meter_reindex" : tactic => withMainContext do
  let mut kept := #[]
  for g in ← castGoals false do
    if let some (_,a,b) := (← g.getType).eq? then
      if ← withTransparency .reducible (isDefEq a b) then
        g.assign (← mkEqRefl a)
        continue
    kept := kept.push g
  replaceMainGoal kept.toList

private theorem moveRec {ι α : Type} (a : ι) (dom : ∀ i : ι, a=i → Prop)
    (P : ∀ i : ι, a=i → VerifierProgram α) (pr : ∀ i : ι, a=i → List Ev → Prop)
    (po : ∀ i : ι, a=i → α → List Ev → Prop)
    (ε L T : ∀ i : ι, a=i → ENNReal)
    (F : dom a rfl → Spec (P a rfl) (pr a rfl) (po a rfl) (ε a rfl) (L a rfl) (T a rfl))
    {b : ι} (e : a=b) (w : dom b e) (cap : Nat → ENNReal) (h : ∀ u, Meter (F u) cap) :
    Meter ((Eq.rec (motive:=fun i eq => dom i eq →
      Spec (P i eq) (pr i eq) (po i eq) (ε i eq) (L i eq) (T i eq)) F e) w) cap := by
  cases e; exact h w

/-- Transport both the verifier fragment and its invariants through a dependent case split. -/
elab "meter_rec" : tactic => withMainContext do
  let (s, cap) ← meterGoal
  let cs := s.getAppArgs
  let dep := s.getAppFn.isConstOf ``Eq.rec
  unless (dep || s.getAppFn.isConstOf ``Eq.ndrec) && cs.size == 7 do
    throwError "expected an applied equality transport"
  let args ← withLocalDeclD `i cs[0]! fun i => do
    withLocalDeclD `eq (← mkEq cs[1]! i) fun eq => do
      let xs := #[i,eq]
      let body := meterHead (mkAppN cs[2]! (if dep then xs else #[i]))
      let dom ← mkLambdaFVars xs body.bindingDomain!
      let spec := meterHead (body.bindingBody!.instantiate1 (mkConst ``True.intro))
      let fields := spec.getAppArgs
      let mut fams := #[cs[1]!,dom]
      for j in [1:7] do fams := fams.push (← mkLambdaFVars xs fields[j]!)
      return fams
  let lem ← mkAppM ``moveRec (args ++ #[cs[3]!,cs[5]!,cs[6]!,cap])
  replaceMainGoal (← (← getMainGoal).apply lem)

private theorem paidYes {P : VerifierProgram α} {pr po ε L T} (q : Prop) (dec : Decidable q)
    (A : q → Spec P pr po ε L T) (B : ¬q → Spec P pr po ε L T) (cap : Nat → ENNReal)
    (e : q) (h : Meter (A e) cap) : Meter (@dite _ q dec A B) cap := by simp only [dite_eq_left e]; exact h

private theorem paidNo {P : VerifierProgram α} {pr po ε L T} (q : Prop) (dec : Decidable q)
    (A : q → Spec P pr po ε L T) (B : ¬q → Spec P pr po ε L T) (cap : Nat → ENNReal)
    (e : ¬q) (h : Meter (B e) cap) : Meter (@dite _ q dec A B) cap := by simp only [dite_eq_right e]; exact h


private theorem paidCases {P : VerifierProgram α} {pr po ε L T} (q : Prop) (dec : Decidable q)
    (A : q → Spec P pr po ε L T) (B : ¬q → Spec P pr po ε L T) (cap : Nat → ENNReal)
    (yes : ∀ e, Meter (A e) cap) (no : ∀ e, Meter (B e) cap) : Meter (@dite _ q dec A B) cap := by
  by_cases h : q
  · exact paidYes q dec A B cap h (yes h)
  · exact paidNo q dec A B cap h (no h)

private def paidBranch (proof : Option Expr) : TacticM Unit := do
  let (s, cap) ← meterGoal
  unless s.getAppFn.isConstOf ``dite do throwError "expected a conditional specification"
  let c := s.getAppArgs
  let args := #[c[1]!,c[2]!,c[3]!,c[4]!,cap]
  let lem ← match proof with
    | none => mkAppM ``paidCases args
    | some v => do
      let nm := if ← isDefEq (← inferType v) c[1]! then ``paidYes else ``paidNo
      mkAppM nm (args.push v)
  replaceMainGoal (← (← getMainGoal).apply lem)

elab "meter_split" : tactic => withMainContext (paidBranch none)
elab "meter_choose " e:term : tactic => withMainContext do
  paidBranch (some (← elabTerm e none))

private theorem peelCongr {P P' : VerifierProgram α} {pr po ε L T} (S : Spec P pr po ε L T)
    (cap : Nat → ENNReal) (e : P=P') (h : Meter S cap) : Meter (S.congr e) cap := h.congr

private theorem peelMono {P : VerifierProgram α} {pr po ε L T pr' po' ε' L' T'}
    (S : Spec P pr po ε L T) (cap : Nat → ENNReal) (a b c d e) (h : Meter S cap) :
    Meter (S.mono (Pre':=pr') (Post':=po') (εmax':=ε') (L':=L') (T':=T') a b c d e) cap := h.mono

private theorem peelFrame {P : VerifierProgram α} {pr po ε L T} (S : Spec P pr po ε L T)
    (cap : Nat → ENNReal) (R stable) (h : Meter S cap) : Meter (S.frame R stable) cap := h.frame

/-- Use the very weakening or frame arguments in the original spec, including proof-irrelevant ones. -/
elab "meter_peel" : tactic => withMainContext do
  let (s, cap) ← meterGoal
  let c := s.getAppArgs
  let lem ← if s.getAppFn.isConstOf ``Spec.mono then
      mkAppM ``peelMono (#[c[c.size-6]!,cap] ++ c.extract (c.size-5) c.size)
    else if s.getAppFn.isConstOf ``Spec.frame then
      mkAppM ``peelFrame #[c[c.size-3]!,cap,c[c.size-2]!,c.back!]
    else if s.getAppFn.isConstOf ``Spec.congr then
      mkAppM ``peelCongr #[c.back!,cap,c[c.size-2]!]
    else throwError "expected a weakening, frame or program equality, got {s.getAppFn}"
  replaceMainGoal (← (← getMainGoal).apply lem)

/-- The tactic-generated case split transports the precondition and the postcondition along
the same option equality. Recover both families from the eliminator's motive. -/
macro "meter_winner" : tactic => `(tactic|
  (apply Meter.optionCases <;> intros <;> meter_rec <;> intro _ <;> meter_peel <;> meter_peel))

end MldsaGkr.Proof.Protocol

