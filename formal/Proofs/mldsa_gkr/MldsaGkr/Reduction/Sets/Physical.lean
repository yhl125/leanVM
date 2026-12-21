import MldsaGkr.Reduction.Sets.Order

namespace MldsaGkr.Reduction.Sets
open MLDSA.Spec Bridge.Sets Rows.Parametric
open Bridge.StatementTree (Digest)
open ProductDescent (Tree)

variable {p : Params} {v : View}

theorem position_good (hp : Wide p) (c : Cubes p v) (w : LinearBits p v)
    (k : Halves p v) (h : HashWords p v) (t : Terminals p v) :
    PositionGood p v :=
  ⟨rounds p v k, samplers c w (fun r j => squeeze (h.matrix r j)) (squeeze h.ball),
   record c w, hint_pins c w, graphs hp t, transcript hp h w⟩

theorem physical_reductions {E : Type} [Field E] [CharP E 2] (embed : BitVec 64 ↪ E)
    (hp : Wide p) (n : Nat) (_hn : 1 ≤ n) (cap : 17 + depth n ≤ 40)
    (d : Digest) (g : Stack (2^depth n))
    (c : ∀ i, Cubes p (position g i)) (w : ∀ i, LinearBits p (position g i))
    (k : ∀ i, Halves p (position g i)) (h : ∀ i, HashWords p (position g i))
    (t : ∀ i, Terminals p (position g i)) (tree : TreeWords p n g d)
    (β : E) (shift : ShiftOK embed p g β) (roots : Tree → E)
    (steps : ∀ a, Descent (committed embed p g β a) (depth n+rowLog p a) (roots a))
    (pass : roots .xa * roots .sc * roots .hd = roots .ah * roots .sj * roots .rd) :
    PhysicalGood p n d g :=
  ⟨fun i => position_good hp (c i) (w i) (k i) (h i) (t i),
   products embed p g β hp (by omega) shift c w roots steps pass,
   statement hp tree⟩

end MldsaGkr.Reduction.Sets
