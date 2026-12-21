import MldsaGkr.Proof.Opening.Sets.Claims
import MldsaGkr.Proof.Opening.OutsideDomain

namespace MldsaGkr.Proof.Opening.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant depth_le)
open MldsaGkr.Verifier (pointStart oodPoint oodAnswer)
open Verifier.Sets
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front

theorem read_coords (d : Nat) (h : List Ev) (z : List E) (t : List Ev)
    (hn : 17+d = z.length) (hs : pointStart (17+d) (h ++ z.map Ev.sample ++ t) = h.length) :
    ∃ f, oodPoint (17+d) (h ++ z.map Ev.sample ++ t) = some f ∧ List.ofFn f = z :=
  MldsaGkr.Proof.Opening.read_coords _ h z t hn hs

theorem at_return {d l c} (ha : (oodFrag d).after l = some (.ret c)) :
    ∃ z y, z.length = 17+d ∧ l = drawLog z ++ [.read y] ∧ c = oodClaim z y := by
  delta oodFrag at ha
  rw [show 17+d = 16+(d+1) by omega] at ha ⊢
  exact MldsaGkr.Proof.Opening.at_return (p := d+1) ha

/-- Four header reads and one root event precede the point. The answer is the
    next event, even when a continuation has appended a suffix. -/
theorem read_point_answer {d : Nat} (h : List Ev) (len : h.length = 5)
    (z : List E) (hz : z.length = 17+d) (y : E) (t : List Ev) :
    let hist := h ++ z.map Ev.sample ++ (.read y :: t)
    pointStart (17+d) hist = 5 ∧
    (∃ f, oodPoint (17+d) hist = some f ∧ List.ofFn f = z) ∧
    oodAnswer (17+d) hist = some y := by
  refine ⟨rfl,read_coords d h z _ hz.symm len.symm,?_⟩
  have read : (h ++ z.map Ev.sample ++ (.read y :: t))[5+(17+d)]? = some (.read y) := by
    rw [List.getElem?_append_right (by simp [len,hz])]
    simp only [List.length_append,len,List.length_map,hz,Nat.sub_self,List.getElem?_cons_zero]
  delta oodAnswer pointStart
  rw [read]
  rfl

theorem inner_outOfDomain_row (p : Params) (hp : Wide p) {d : Nat}
    (ok : DepthOK (variant p hp) d) :
    (Profiles.schedule (variant p hp) d).ℓ₀.choose 2 * (17+d) ≤ 2^(0+64) := by
  obtain ⟨_,_,_,bound,_⟩ := Profiles.levels_ok (variant p hp) ok.1 (depth_le ok)
  rw [Nat.choose_two_right]
  exact bound.trans (by decide)

end MldsaGkr.Proof.Opening.Sets
