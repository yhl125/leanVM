import MldsaGkr.Proof.Protocol.CompiledMatrix
import MldsaGkr.Proof.Protocol.Physical.MatrixScalars
import MldsaGkr.Proof.Protocol.Physical.OutputSum
import MldsaGkr.Proof.Protocol.Physical.MatrixLayout

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
open Profiles (Variant layout)
variable (V : Variant)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private theorem first_take {A} (l r : List A) {k : Nat} (len : l.length=k) :
    (l++r).take k = l := len ▸ List.take_left
private theorem first_drop {A} (l r : List A) {k : Nat} (len : l.length=k) :
    (l++r).drop k = r := len ▸ List.drop_left

theorem matrix_agrees {h} (rhs : Bool) (n : Nat) (d : Verifier.Digest) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) (ho : openingShape V (4+h) os) (hk : k.out.length=25)
    (hs : List.Forall₂ (boundaryShape (4+h)) families vs) (tau pos : List E) (ht : tau.length=20)
    (hp : pos.length=4+h) (t : E) (z y wd : List E) (hz : z.length=6) (hy : y.length=4+h)
    (hw : wd.length=17) (x : Fin (roundCount (4+h)) → E) (split : List.ofFn x=z++(y++wd)) :
    nativeLinear V rhs n (4+h) d k os vs tau pos t (z++(y++wd)) =
      evalSide rhs x (combined (publicRows V n (4+h) d os k vs) (fun i => (tau++pos).getD i.val 0) t) := by
  let th := thetaArray V t
  have enough : 44≤th.size := by rw [theta_size]; cases V <;> decide +kernel
  change Verifier.Sets.linearAt V rhs n (4+h) d k os vs tau pos (thetaArray V t) (z++(y++wd)) = _
  rw [linear_parts,matrix_layout]
  unfold nativeParts
  dsimp only
  rw [first_take z (y++wd) hz,first_drop z (y++wd) hz,first_take y wd hy,first_drop y wd hy]
  rw [sum_add_distrib,constraintRows_matrix V x z y wd split hz hy hw rhs tau pos ht hp,
    openings_matrix V x z y wd split hz hy hw rhs os ho,
    families_matrix V x z y wd split hz hy hw rhs vs hs,
    folded_heads V x z y wd split hz hy hw rhs n d os k vs tau pos ht hp,
    folded_digest V x z y wd split hz hy hw rhs n d os k vs tau pos ht hp,
    lanes_matrix V x z y wd split hz hy hw rhs n k hk _ enough]
  have order (a b c d e f g i : E) :
      a + (b+c) + d + (e+f) + g + i = a + e + g + (f+i) + d + b + c := by ac_rfl
  exact order _ _ _ _ _ _ _ _

private theorem public_at (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (vs : List InputsMsg) (tau pos : List E) (t : E) (r : List E) :
    nativeLinear V true n p d k os vs tau pos t [] = nativeLinear V true n p d k os vs tau pos t r := by
  have b (f : Nat) (y : List E) (th : Array E) (c : GadgetClaim) (ts : List E) :
      Verifier.Sets.boundaryTerm V true (fun _ => 0) p f y th c ts = Verifier.Sets.boundaryTerm V true (fun _ => 0) p f [] th c ts := by
    delta Verifier.Sets.boundaryTerm
    simp only [ite_true]
  have bit (a b : List E) : localBit true a b = fun _ => 0 := rfl
  have word (z y w : List E) : nativeWord true z y w = fun _ _ => 0 := rfl
  rw [nativeLinear,nativeLinear,linear_parts,linear_parts]
  simp only [nativeParts,bit,word,nativeOpening,ite_true,b]

theorem matrix_public {h} (n : Nat) (d : Verifier.Digest) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) (ho : openingShape V (4+h) os) (hk : k.out.length=25)
    (hs : List.Forall₂ (boundaryShape (4+h)) families vs) (xs : List E) (t : E) (hl : xs.length=20+(4+h)) :
    nativeLinear V true n (4+h) d k os vs (xs.take 20) (xs.drop 20) t [] =
      combined (publicRows V n (4+h) d os k vs) (fun i => xs.getD i.val 0) t none := by
  let z := List.replicate 6 (0:E)
  let y := List.replicate (4+h) (0:E)
  let wd := List.replicate 17 (0:E)
  let r := z++(y++wd)
  let x := fun i : Fin (roundCount (4+h)) => r.getD i.val 0
  have split : List.ofFn x = r := ofFn_getD (by simp [r,z,y,wd,roundCount,wordDim]; lia)
  rw [public_at V _ _ _ _ _ _ _ _ _ r]
  have proof := matrix_agrees V true n d os k vs ho hk hs (xs.take 20) (xs.drop 20) (by simp [hl]) (by simp [hl])
    t z y wd (by simp [z]) (by simp [y]) (by simp [wd]) x split
  simpa only [List.take_append_drop,evalSide,ite_true,publicCoord,LinearMap.proj_apply,r] using proof

theorem matrix_coefficient {h} (n : Nat) (d : Verifier.Digest) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) (ho : openingShape V (4+h) os) (hk : k.out.length=25)
    (hs : List.Forall₂ (boundaryShape (4+h)) families vs) (tau pos r : List E) (t : E)
    (ht : tau.length=20) (hp : pos.length=4+h) (hr : r.length=23+(4+h)) :
    nativeLinear V false n (4+h) d k os vs tau pos t r = coefficient (fun i => r.getD i.val 0)
      (combined (publicRows V n (4+h) d os k vs) (fun i => (tau++pos).getD i.val 0) t) := by
  let z := r.take 6
  let y := (r.drop 6).take (4+h)
  let wd := (r.drop 6).drop (4+h)
  have all : z++(y++wd) = r := by simp [z,y,wd]
  have split : List.ofFn (fun i : Fin (roundCount (4+h)) => r.getD i.val 0) = z++(y++wd) := by
    rw [all]
    exact ofFn_getD (by rw [hr]; unfold roundCount wordDim; lia)
  have proof := matrix_agrees V false n d os k vs ho hk hs tau pos ht hp t z y wd
    (by simp [z,hr]; lia) (by simp [y,hr]; lia) (by simp [wd,hr]; lia) _ split
  rwa [all] at proof

end
end MldsaGkr.Proof.Protocol.Physical
