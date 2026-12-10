import MldsaGkr.Soundness.Queries
import LeanVM.Protocol.EndToEnd.Sound.ReplayUpTo

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)

def opOf : Verifier.Op → Sound.Op
  | .read => .read
  | .draw => .sample
  | .work b => .grind b
  | .commit h w => .commit h w 0
  | .query => .query 0 0 0

def skFront (p : ℕ) : List Sound.Op :=
  List.replicate 4 .read ++ skCommitStack (16 + p) 1 (rootRowWords 6) ++ (reduceOps p).map opOf

def skInner (p : ℕ) : List Sound.Op := skFront p ++ ([.sample] ++ skWhir (16 + p) 1)

def mOff (p : ℕ) : ℕ := (skFront p).length + 1

theorem skelP_of_fits {α : Type} {Q : α → Prop} {ops : List Verifier.Op} {P : VerifierProgram α}
    (h : MldsaGkr.Verifier.Fits Q ops P)
    (hplain : ∀ op ∈ ops, (∀ ht w, op ≠ .commit ht w) ∧ op ≠ .query) :
    SkelP P (ops.map opOf) Q := by
  induction h with
  | ret ha => exact SkelP.ret ha
  | fail => exact SkelP.fail _ _
  | read _ ih => exact SkelP.read fun x ↦ ih x fun op hm ↦ hplain op (List.mem_cons_of_mem _ hm)
  | draw _ ih => exact SkelP.sample fun x ↦ ih x fun op hm ↦ hplain op (List.mem_cons_of_mem _ hm)
  | work _ ih => exact SkelP.grind (ih fun op hm ↦ hplain op (List.mem_cons_of_mem _ hm))
  | commit => exact False.elim ((hplain _ List.mem_cons_self).1 _ _ rfl)
  | query => exact False.elim ((hplain _ List.mem_cons_self).2 rfl)

theorem DecP.mapRet {α β γ : Type} {P : VerifierProgram α} {g : α → γ} {dec : List Ev → Option γ}
    (hp : DecP P g dec) (w : α → β) (g' : β → γ) (hw : ∀ a, g' (w a) = g a) :
    DecP (P.bind fun a ↦ .ret (w a)) g' dec := by
  intro hist b hb
  obtain ⟨a, h₁, h₂, rfl, ha, hret⟩ := after_bind_ret hb
  obtain ⟨rfl, rfl⟩ := after_ret_eq hret
  simpa only [List.append_nil, hw] using hp h₁ a ha

end MldsaGkr.Extraction
