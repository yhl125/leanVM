import InnerProver.Rpm.Origin

namespace MldsaGkr.Prover.RpmProof
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Complete LeanVM.Prover
open Fixed (draws)
open Coins (Recorded tapeFrom)

private theorem draws_append (h t : List Ev) : draws (h ++ t) = draws h ++ draws t := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp only [List.cons_append, draws, ih]

-- Tree levels can depend on arbitrary hash replies. Only height and word
-- determine the rows delivered to the script and the verifier.
private def aligned (ts : List (Tree × Nat)) (cs : Commits) :=
  ts.map (fun t => (t.1.height, t.1.word)) = cs.map (fun c => (c.1, c.2.2))

private theorem rows_eq {ts : List (Tree × Nat)} {cs : Commits}
    {i : Nat} {ps : List Nat} {rows : List (List K)}
    (ha : aligned ts cs) (hr : answerOf cs i ps = some rows) :
    ∃ t r, ts[i]? = some (t,r) ∧ ps.map (fun q => t.word (q % 2^t.height)) = rows := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hr
  have eq := congrArg (fun l => l[i]?) ha
  simp only [List.getElem?_map, hc, Option.map_some] at eq
  obtain ⟨⟨t,r⟩,ht,e⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact ⟨t,r,ht,by rw [a,b]⟩

private def mark (p : Nat) (h : List Ev) (r : Recorded) : Option (Bool × Wire) :=
  r.1.map fun bs => (flag p (draws h ++ r.2), bs)

-- Refine LeanVM.Prover.runFrom_eq_proveFromM (Prover/Refine).
-- Retain the monitor at return and discard it on nonce exhaustion.
private theorem replay_from {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Wire → m Digest256) (F : KeccakState → m KeccakState)
    (p f : Nat) (S : Script Bool)
    (origin : ∀ h v, S.walk h = some (.ret v) → v = flag p (draws h))
    (P : VerifierProgram Bool) (s : Script Bool) (sp : Sponge) (h : List Ev)
    (ts : List (Tree × Nat)) (cs : Commits)
    (hw : S.walk h = some s) (ha : aligned ts cs)
    (hf : Follows (fun _ _ v => v = true) s P cs) :
    markedFrom H F f P (some s) sp ts =
      mark p h <$> tapeFrom H F (Strategy.ofScript S 0) f P sp h ts := by
  induction P generalizing s sp h ts cs with
  | fail => cases s <;> contradiction
  | ret =>
    cases s <;> simp only [Follows] at hf
    simp only [markedFrom, tapeFrom, map_pure, mark, Option.map_some, List.append_nil,
      origin _ _ hw]
  | read k ih =>
    cases s <;> simp only [Follows] at hf
    rename_i x _
    simp only [markedFrom,tapeFrom,ofScript_msg,hw,Script.msgOf,Script.afterSend,map_bind]
    congr 1
    funext sp'
    rw [ih _ _ _ (h ++ [.read x]) _ _ (by rw [Script.walk_append,hw]; rfl) ha hf]
    simp only [bind_pure_comp,Functor.map_map,Function.comp_def,mark,draws_append,draws,
      List.append_nil,Option.map_map,Prod.map,id_eq]
  | sample k ih =>
    cases s <;> simp only [Follows] at hf
    simp only [markedFrom,tapeFrom,map_bind,Script.afterSample]
    congr 1
    funext r
    rw [ih r.1 _ _ (h ++ [.sample r.1]) _ _ (by rw [Script.walk_append,hw]; rfl) ha (hf _)]
    rw [Functor.map_map]
    congr 1
    funext a
    simp only [mark,draws_append,draws,List.append_assoc,List.singleton_append]
  | grind bits k ih =>
    cases s <;> simp only [Follows] at hf
    rw [markedFrom,tapeFrom,map_bind]
    congr 1
    funext o
    cases o with
    | none => simp [mark]
    | some n =>
      simp only [map_bind,Script.afterGrind]
      congr 1
      funext r
      rw [ih _ _ (h ++ [.grind bits]) _ _ (by rw [Script.walk_append,hw]; rfl) ha hf]
      simp only [bind_pure_comp,Functor.map_map,Function.comp_def,mark,draws_append,draws,
        List.append_nil,Option.map_map,Prod.map,id_eq]
  | commit ht w row k ih =>
    cases s <;> simp only [Follows] at hf
    rename_i W _
    simp only [markedFrom,tapeFrom,ofScript_word,hw,Script.wordOf,Script.afterCommit,
      buildTreeWithHash,bind_assoc,pure_bind,map_bind]
    congr 1
    funext leaves
    congr 1
    funext levels
    congr 1
    funext sp0
    congr 1
    funext sp1
    rw [ih _ _ (h ++ [.commit ht w W]) (ts ++ [((⟨ht,W,levels.toArray⟩ : Tree),row)]) (cs ++ [(ht,w,W)])
      (by rw [Script.walk_append,hw]; rfl)
      (by unfold aligned at ha ⊢; rw [List.map_append,List.map_append,ha]; rfl) hf.2]
    simp only [bind_pure_comp,Functor.map_map,Function.comp_def,mark,draws_append,draws,
      List.append_nil,Option.map_map,Prod.map,id_eq]
  | query i ps k ih =>
    cases s <;> simp only [Follows] at hf
    obtain ⟨rows,hr,_,rest⟩ := hf
    obtain ⟨t,r,ht,rfl⟩ := rows_eq ha hr
    simp only [markedFrom,tapeFrom,ht,Script.afterQuery]
    rw [ih _ _ _ (h ++ [.query (ps.map (fun q => t.word (q % 2^t.height)))]) _ _
      (by rw [Script.walk_append,hw]; rfl) ha rest]
    simp only [bind_pure_comp,Functor.map_map,Function.comp_def,mark,draws_append,draws,
      List.append_nil,Option.map_map,Prod.map,id_eq]

theorem replay_marked {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Wire → m Digest256) (F : KeccakState → m KeccakState)
    (p f : Nat) (S : Script Bool) (P : VerifierProgram Bool) (seed : KeccakState)
    (origin : ∀ h v, S.walk h = some (.ret v) → v = flag p (draws h))
    (hf : Follows (fun _ _ v => v = true) S P []) :
    runMarked H F P S seed f =
      (fun r : Recorded => r.1.map fun bs => (flag p r.2, bs)) <$>
        tapeFrom H F (Strategy.ofScript S 0) f P ⟨seed,[],none⟩ [] [] :=
  replay_from H F p f S origin P S _ [] [] [] rfl rfl hf

end MldsaGkr.Prover.RpmProof
