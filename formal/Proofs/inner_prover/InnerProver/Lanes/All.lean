import InnerProver.Lanes.Rounds
import InnerProver.Root.Canonical
import InnerProver.Root.Commit
import MldsaGkr.Proof.Keccak.Honest
import LeanVM.Prover.Assemble

namespace MldsaGkr.Prover
open Root Proof.Keccak
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.KeccakGkr
open LeanVM.Prover LeanVM.Prover.KeccakGkr

namespace Lanes

theorem zero (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g) :
    ZeroOn (delta (shape n) (sized n g)) [] (depth n + 13) := by
  have eqs := (good_views n D g hg).2.2.2.2.2
  exact (keccak_table_iff _ _).mp ⟨eqs.first, eqs.second⟩

/-- Read in place, without building another column for the reduction. -/
def col (n : Nat) (g : WordStack n) (x : Nat) : K :=
  K.ofLane (Bridge.MatrixBinding.wordView g x)

theorem agree (n : Nat) (g : WordStack n) :
    ColAgree (depth n + 3) (col n g) (qk (shape n) (sized n g)) := by
  intro x _
  exact (stackColumn_read _ g x).symm.trans (stackColumn_qk n g x)

/-- The same equality weights serve all 25 physical output lanes. -/
def outputs (n : Nat) (g : WordStack n) (inst : List E) : List E :=
  let eq := eqTable inst
  (List.range 25).map fun l =>
    sumRange (2 ^ (depth n + 7)) fun x =>
      eq.getD x 0 * ofK (wiredK (shape n) (sized n g) x l)

theorem outputs_length (n : Nat) (g : WordStack n) (inst : List E) :
    (outputs n g inst).length = 25 := by
  simp only [outputs, List.length_map, List.length_range]

theorem outputs_true (n : Nat) (g : WordStack n) (inst : List E)
    (hi : inst.length = depth n + 7) :
    wireTrue (shape n) (sized n g) inst (outputs n g inst) := by
  intro l hl
  unfold outputs
  rw [List.getD_map_range _ hl, sumRange_eq, stepMle]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [eqTable_getD_lt inst (by rw [hi]; exact Finset.mem_range.mp hx)]

-- With equal returns, Corr identifies the scripts, including every continuation.
private theorem script_eq {α : Type} {s t : Script α} (h : Corr Eq s t) : s = t := by
  induction s generalizing t with
  | ret a => cases t <;> simp_all [Corr]
  | send x k ih => cases t <;> simp_all [Corr]; exact ih h.2
  | sample k ih => cases t <;> simp_all [Corr, funext_iff]; exact fun x => ih x (h x)
  | grind k ih => cases t <;> simp_all [Corr]; exact ih h
  | commit w k ih => cases t <;> simp_all [Corr]; exact ih h.2
  | query k ih => cases t <;> simp_all [Corr, funext_iff]; exact fun x => ih x (h x)

/-- Recover the opening result discarded by keccakProve. -/
def opening (n : Nat) (g : WordStack n) (inst a out : List E) : Script (List E × List E) :=
  let claim := Verifier.laneClaim a out
  Script.alongside (verifyKeccak (depth n + 7) inst claim ([],0))
    (reduce (col n g) (depth n + 3) inst claim ([],0))

theorem opening_complete (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g)
    (inst a : List E) (hi : inst.length = depth n + 7) (ha : a.length = 5) (cs : Commits) :
    let out := outputs n g inst
    Follows (fun cs' b r => cs' = cs ∧ b = r ∧
      slicesTrue (depth n + 7) (qk (shape n) (sized n g)) r.1 r.2)
      (opening n g inst a out)
      (verifyKeccak (depth n + 7) inst (Verifier.laneClaim a out) ([],0)) cs := by
  have hf := follows_lanes (shape n) (sized n g) hi (outputs_length n g inst) ha
    (zero n D g hg) (outputs_true n g inst hi) cs
  have hc := corr_lanes (shape n) (sized n g) (agree n g) hi a (outputs n g inst)
  have he := corr_alongside _ _ _ cs (noQuery_hKeccak _ _ _ _ _) hc hf
  have eq := script_eq (Corr.mono (R' := Eq) (fun _ _ h => h.choose_spec.2.1.symm) _ _ he)
  simp only [opening, reduce_eq]
  rw [eq]
  exact hf

end Lanes

def lanesScript (n : Nat) (g : WordStack n) : Script Verifier.KeccakResult := do
  let inst ← Script.sampleN (depth n + 7)
  let out := Lanes.outputs n g inst
  Script.sendList out
  let a ← Script.sampleN 5
  let (point, slices) ← Lanes.opening n g inst a out
  return ⟨inst, out, point, slices⟩

-- Keep the already verified reduction opaque while composing the transcript.
attribute [local irreducible] Follows Lanes.outputs Lanes.opening verifyKeccak in
theorem lanes_complete (n : Nat) (D : D32) (g : WordStack n) (hg : Good n D g) (cs : Commits) :
    Follows (fun cs' b k => cs' = cs ∧ b = k ∧
      k.inst.length = depth n + 7 ∧ k.out.length = 25 ∧
      wireTrue (shape n) (sized n g) k.inst k.out ∧
      slicesTrue (depth n + 7) (qk (shape n) (sized n g)) k.point k.slices)
      (lanesScript n g) (Verifier.keccakFrag (depth n)) cs := by
  unfold lanesScript Verifier.keccakFrag
  simp only [grindingBits, VerifierProgram.grindProofOfWork, ite_true,
    VerifierProgram.ret_bind, VerifierProgram.bind_eq]
  refine Follows.bind_of (Follows.sampleN_sampleN cs (depth n + 7)) ?_
  rintro cs₁ inst _ ⟨rfl, rfl, hi⟩
  have ho := Lanes.outputs_length n g inst
  have hs := Follows.sendList_readN cs₁ (Lanes.outputs n g inst)
  rw [ho] at hs
  refine Follows.bind_of hs ?_
  rintro cs₂ _ _ ⟨rfl, rfl⟩
  refine Follows.bind_of (Follows.sampleN_sampleN cs₂ 5) ?_
  rintro cs₃ a _ ⟨rfl, rfl, ha⟩
  refine Follows.bind_of (Lanes.opening_complete n D g hg inst a hi ha cs₃) ?_
  rintro _ _ _ ⟨rfl, rfl, h⟩
  exact Follows.ret_ret ⟨rfl, rfl, hi, ho, Lanes.outputs_true n g inst hi, h⟩

end MldsaGkr.Prover
