import MldsaGkr.Bridge.Sets.Matrix
import MldsaGkr.Bridge.Sets.Challenge
import MldsaGkr.Bridge.Sets.Decode
import MldsaGkr.Bridge.PhysicalGadgets.Stack
import MldsaGkr.Rows.GraphPadding
import MldsaGkr.Rows.Butterflies

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Lattice.Parametric
open MldsaGkr.Rows (value)
open MldsaGkr.Rows.Parametric (Wide word table)
open _root_.Gadget.Netlist (Bits)
open PhysicalGadgets (read_decode)

variable (p : Params) (v : View)

def startBit (m : Member p) (k : Fin 256) (b : Nat) :=
  if m.val < p.l then (value (responsePort p v m.val k.val)).testBit b
  else if m.val < p.l+p.k then rd p v (256*(m.val-p.l)+k.val) b
  else if m.val < p.l+2*p.k then
    if b < 13 then false else keyBit p v (m.val-(p.l+p.k)) k.val (b-13)
  else signed p v k b

def stageBit (m : Member p) (s : Fin 9) (k : Fin 256) (b : Nat) :=
  if s.val = 0 then startBit p v m k b else stage p v m.val (s.val-1) k.val b

def trace (m : Member p) : Lattice.Trace := fun s k => bitValue (stageBit p v m s k) 23
def bfK (m : Member p) : Lattice.Aux := fun h j => bitValue (aux p v m h j) 24
def flag (b : Nat) (m : Member p) : Lattice.Aux := fun h j => (aux p v m h j b).toNat
def pwK (a : Rows p) : Int := bitValue (quotient p v a.val) 26
def residue (a : Rows p) : Int := word (rd p v a.val) 0 23

def bf (m : Member p) (h : Fin 8) (j : Fin 128) (b : Nat) :=
  if b = 0 then true
  else if b < 24 then stageBit p v m h.castSucc (Lattice.address h j false) (b-1)
  else if b < 47 then stageBit p v m h.castSucc (Lattice.address h j true) (b-24)
  else if b < 70 then stageBit p v m h.succ (Lattice.address h j false) (b-47)
  else if b < 93 then stageBit p v m h.succ (Lattice.address h j true) (b-70)
  else if b < 119 then aux p v m h j (b-93)
  else false

def pw (r : Fin p.k) (f : Fin 256) (b : Nat) :=
  if b = 0 then true
  else if ha : b < 1+23*p.l then
    ah p v (f.val + 256*(p.l*r.val+(b-1)/23)) ((b-1)%23)
  else if hz : b < 1+46*p.l then
    stageBit p v (z p ⟨(b-(1+23*p.l))/23,by omega⟩) 8 f ((b-(1+23*p.l))%23)
  else if b < 24+46*p.l then stageBit p v (c p) 8 f (b-(1+46*p.l))
  else if b < 47+46*p.l then stageBit p v (t p r) 8 f (b-(24+46*p.l))
  else if b < 70+46*p.l then stageBit p v (w p r) 8 f (b-(47+46*p.l))
  else if b < 96+46*p.l then quotient p v (row p r f).val (b-(70+46*p.l))
  else false

theorem bf_ports (m : Member p) (h : Fin 8) (j : Fin 128) :
    butterflyPorts (bf p v m h j) (trace p v m) (bfK p v m)
      (flag p v 24 m) (flag p v 25 m) h j := by
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl,rfl⟩
  all_goals
    apply read_decode
    intro b hb
    simp (disch := omega) only [bf,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

theorem pw_ports (r : Fin p.k) (f : Fin 256) :
    productPorts p (pw p v r f) (trace p v) (accepted p v) (pwK p v) r f := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro j
    unfold accepted word
    apply read_decode
    intro b hb
    simp (disch := omega) only [pw,dite_eq_left,ite_eq_right,cell,Nat.zero_add,
      show (1+23*j.val+b-1)/23 = j.val by omega,show (1+23*j.val+b-1)%23 = b by omega]
  · intro j
    apply read_decode
    intro b hb
    simp (disch := omega) only [pw,ite_eq_right,dite_eq_left,dite_eq_right,
      show (1+23*p.l+23*j.val+b-(1+23*p.l))/23 = j.val by omega,
      show (1+23*p.l+23*j.val+b-(1+23*p.l))%23 = b by omega]
  all_goals
    apply read_decode
    intro b hb
    simp (disch := omega) only [pw,ite_eq_left,ite_eq_right,dite_eq_right,Nat.add_sub_cancel_left]

def evaluate := if p.k = 6 then _root_.Gadget.Netlist.Pointwise65.eval
  else _root_.Gadget.Netlist.Pointwise87.eval

theorem certificate (hp : Wide p) : ∀ u : Bits, u 0 = true →
    ((evaluate p u).all id = true ↔ _root_.Gadget.Netlist.Products.fromInputs p.l u = 0) := by
  rcases hp with rfl|rfl
  · exact _root_.Gadget.Netlist.Pointwise65.accepts_iff
  · exact _root_.Gadget.Netlist.Pointwise87.accepts_iff

structure Graphs : Prop where
  forward : ∀ m h j, (_root_.Gadget.Netlist.Butterfly.eval false (slot h j) (bf p v m h j)).all id = true
  products : ∀ r f, (evaluate p (pw p v r f)).all id = true
  unused : ∀ a, 256*p.k ≤ a → a < 2048 → bitValue (quotient p v a) 26 = q

theorem graph_equations (hp : Wide p) (h : Graphs p v) :
    (∀ m, Lattice.Residuals (trace p v m) (bfK p v m) (flag p v 24 m) (flag p v 25 m)) ∧
      Pointwise p (trace p v) (accepted p v) (pwK p v) := by
  exact ⟨fun m => (forward _ _ _ _ _ (bf_ports p v m) (h.forward m)).1,
    (products p (evaluate p) (certificate p hp) _ _ _ _ (pw_ports p v) h.products).1⟩

-- The alternative binary row uses the same public selector in each of the six windows.
def windowTable (h : Fin 8) (j : Fin 128) (u : Fin 6) (d : Nat) :=
  table (_root_.Gadget.Netlist.Butterfly.publicTwiddle false (slot h j)).z.val u.val d

theorem window_table (h : Fin 8) (j : Fin 128) (u : Fin 6) (d : Nat) :
    windowTable h j u d = d * (Lattice.twiddle h j).toNat * 16^u.val % q := by
  unfold windowTable table slot Lattice.twiddle
  rw [Int.toNat_natCast]

theorem selected_windows (h : Fin 8) (j : Fin 128) (b : Col) (s : Nat → List Bool)
    (sel : ∀ u < 6, MldsaGkr.Rows.Parametric.windowOK
      (_root_.Gadget.Netlist.Butterfly.publicTwiddle false (slot h j)).z.val b s u) (u : Fin 6) :
    s u.val = MldsaGkr.Rows.bits
      (windowTable h j u (MldsaGkr.Rows.Parametric.piece b u.val)) 23 := by
  have hit := sel u.val u.isLt
  unfold MldsaGkr.Rows.Parametric.windowOK at hit
  dsimp only at hit
  rw [MldsaGkr.Rows.Parametric.word_bits] at hit
  exact (MldsaGkr.Rows.Parametric.window_iff _ _ _ _ (MldsaGkr.Rows.Parametric.word_lt ..) _).mp hit

theorem spare_product (hp : Wide p) (ok : Graphs p v) (a : Nat) (lo : 256*p.k ≤ a) (hi : a < 2048) :
    let k := (⟨bitValue (quotient p v a) 26, bitValue_lt ..⟩ : Fin (2^26))
    (evaluate p (MldsaGkr.Rows.Parametric.zeroProduct p k)).all id = true := by
  exact ((MldsaGkr.Rows.Parametric.product_fill p hp _ (evaluate p) (certificate p hp)).1).mpr
    (ok.unused a lo hi)

end MldsaGkr.Bridge.Sets
