import MldsaGkr.Proof.Protocol.FixedLayer
import LeanVM.Protocol.Whir.Complete.Script

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

variable {V : Type} {n : Nat}

/-- As in Product.Cache, keep the lookup in data. Bind the vector outside
its lambda so the compiler cannot move tabulation into each lookup. -/
structure Cache (α : Type) where
  read : α

def store (f : Fin n → V) : Cache (Fin n → V) :=
  ⟨(Vector.ofFn f).get⟩

theorem store_eq (f : Fin n → V) : (store f).read = f :=
  funext (Vector.get_ofFn f)

def cacheCube (save : V → Cache V) (v : Bits n → V) : Cache (Bits n → V) :=
  let tab := Vector.ofFn (save ∘ v ∘ (address n).symm)
  ⟨fun b => (tab.get (address n b)).read⟩

private theorem cacheCube_eq (save : V → Cache V) (hs : ∀ a, (save a).read = a)
    (v : Bits n → V) : (cacheCube save v).read = v := by
  funext b
  simp only [cacheCube, Vector.get_ofFn, Function.comp_apply, Equiv.symm_apply_apply, hs]

/-- Send the nonredundant coefficients, bind the low bit, then keep only the
smaller cube. The return value includes the final row for the next phase. -/
def phase (bind : E → V → V → V) (save : V → Cache V)
    (send : ∀ {m : Nat}, (Fin m → E) → (Bits (m+1) → V) → List E) :
    {k : Nat} → (Fin k → E) → (Bits k → V) → Script (List E × V)
  | 0, _, v => .ret ([], v Fin.elim0)
  | _+1, r, v => do
    Script.sendList (send (Fin.tail r) v)
    let x ← Script.sampleE
    let (xs, z) ← phase bind save send (Fin.tail r) (cacheCube save (bindTable bind x v)).read
    return (x :: xs, z)

def total (w : E → Bool → E) (K : V → E) (r : Fin n → E) (v : Bits n → V) : E :=
  weighted (fun i => w (r i)) (K ∘ v)

theorem phase_complete (bind : E → V → V → V) (save : V → Cache V) (hs : ∀ v, (save v).read = v)
    (send : ∀ {m : Nat}, (Fin m → E) → (Bits (m+1) → V) → List E)
    (w : E → Bool → E) (K : V → E) (count : Nat) (mode : E → Option E)
    (step : ∀ {m : Nat} (r : Fin (m+1) → E) (v : Bits (m+1) → V) (cs : Commits),
      Follows (fun cs' _ coeff => cs' = cs ∧ ∀ x, polyEval coeff x =
        total w K (Fin.tail r) (bindTable bind x v))
        (Script.sendList (send (Fin.tail r) v))
        (sumcheckRoundPoly count (total w K r v) (mode (r 0))) cs)
    (r : Fin n → E) (v : Bits n → V) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b.1 ∧ b.1.length = n ∧
      a.2 = folded bind (fun i => b.1.getD i.val 0) v ∧ b.2 = K a.2)
      (phase bind save send r v)
      (sumcheck (total w K r v) count ((List.ofFn r).map mode)) cs := by
  induction n with
  | zero =>
    rw [phase, List.ofFn_zero, List.map_nil, sumcheck]
    apply Follows.ret_ret
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp [total, weighted]
    exact congrArg (K ∘ v) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [phase, List.ofFn_succ, List.map_cons, sumcheck]
    refine Follows.bind_of (step r v cs) ?_
    rintro _ _ coeff ⟨rfl, he⟩
    refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
    rintro _ x _ ⟨rfl, rfl⟩
    rw [he, cacheCube_eq save hs]
    refine Follows.bind_of (ih (Fin.tail r) (bindTable bind x v)) ?_
    rintro _ ⟨xs,z⟩ ⟨ys,u⟩ ⟨rfl, h, len, hz, hu⟩
    apply Follows.ret_ret
    exact ⟨rfl, congrArg (x :: ·) h, congrArg Nat.succ len, hz, hu⟩

end MldsaGkr.Prover.Fixed
