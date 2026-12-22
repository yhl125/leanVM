import MldsaGkr.Proof.Protocol.LinearEntry
import LeanVM.Prover.Fast.Prover
import LeanVM.Prover.Mle

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Prover
open MldsaGkr.Verifier (RowOpening KeccakResult)
open Bridge.ConstraintWiring Reduction LinearConsistency KeccakGkr
open TerminalDraw GadgetLayer Proof.Protocol

/-- An update receives a position, a local bit address and its weight. -/
abbrev Push (p : Nat) (A : Type) : Type := Fin (2^p) → Nat → E → A → A

variable {p : Nat} {A : Type}

def each (n : Nat) (f : Fin n → A → A) (a : A) : A :=
  Fin.foldl n (fun x i => f i x) a

def pins : WireSource → List Nat
  | .zero => []
  | .bit a => [a]
  | .portBit t r key b => (portBits t r key b).2

def bits (push : Push p A) (i : Fin (2^p)) (as : List Nat) (w : E) (s : A) : A :=
  as.foldl (fun a j => push i j w a) s

def flat (push : Push p A) (τ : List E) (pv : Array E) (w : E)
    (f : Bridge.ConstraintWiring.Family) : A → A :=
  let eq := eqTable (τ.take (localDim f))
  each (2^localDim f) fun j =>
    let r := j.val / stride f
    let b := j.val % stride f
    if f.active r b then
      let pair := f.pins r b
      let as := pins pair.1 ++ pins pair.2
      let v := w * eq.getD j 0
      each (2^p) fun i => bits push i as (v * pv.getD i 0)
    else id

def opening (push : Push p A) (w : E) (o : RowOpening) : A → A :=
  let eq := eqTable o.point
  let pos := eqTable o.position
  each (2^p) fun i =>
    let v := w * pos.getD i 0
    each (2^o.point.length) fun j => push i (o.base+j.val) (v * eq.getD j 0)

def boundary (push : Push p A) (w : E) (f : TerminalDraw.Family) (v : InputsMsg)
    (stage : Nat) : A → A :=
  let c := v.1
  let ws := c.weights.toArray
  let pos := Array.ofFn fun i : Fin (2^p) => gadgetPosition p c i
  each (2^memberBits f) fun m =>
    each 1024 fun s =>
      let u := gadgetLocal p f c stage m s
      if u = 0 then id else
        let a := w * u
        each (inputWidth f) fun j =>
          let addrs := (localForm f m s j).2
          let b := a * ws.getD j 0
          each (2^p) fun i => bits push i addrs (b * pos.getD i 0)

abbrev Words : Type := List (Nat × Nat)
local instance : Zero Words := ⟨[]⟩

def word (i w : Nat) : Words := [(i,w)]

def block (n p i t l : Nat) : Words :=
  Native.block (· ++ ·) n p i t l word (fun _ => [])

def output (n p i t l : Nat) : Words :=
  Native.output (· ++ ·) n p i t l word (fun _ => [])

def sendWord (push : Push p A) (w : E) (i a : Nat) : A → A :=
  if h : i < 2^p then
    each 64 fun j => push ⟨i,h⟩ (64*a+j.val) (w * LeanVM.Protocol.Verifier.eOfNat (2^j.val))
  else id

def words (push : Push p A) (w : E) (ws : Words) (s : A) : A :=
  ws.foldl (fun a k => sendWord push w k.1 k.2 a) s

def head (push : Push p A) (n : Nat) (τ : List E) (pv : Array E) (w : E) : A → A :=
  let eq := eqTable (τ.take 10)
  each (2^p) fun i =>
    let v := w * pv.getD i 0
    each 1024 fun j =>
      if j.val/32 < 22 ∧ j.val%32 < 25 then
        let t := heads.getD (j.val/32) 0
        let l := j.val%32
        words push (v * eq.getD j 0) (word i (iw t l) ++ block n p i t l)
      else id

def digest (push : Push p A) (τ : List E) (pv : Array E) (w : E) : A → A :=
  let eq := eqTable (τ.take 2)
  each (2^p) fun i =>
    if i.val = 0 then
      each 4 fun l => sendWord push (w * pv.getD i 0 * eq.getD l 0) 0 (term 21 l)
    else id

def lane (push : Push p A) (n : Nat) (inst : Array E) (w : E) (l : Fin 25) : A → A :=
  each (2^p) fun i =>
    each 128 fun t => words push (w * inst.getD (i.val + 2^p*t.val) 0) (output n p i t l)

/-- Terms are streamed in the order of the powers, without storing the matrix.
    Public constants are omitted here. They enter the reader's initial claim. -/
def emit (push : Push p A) (n : Nat) (os : List RowOpening) (k : KeccakResult)
    (vs : List InputsMsg) (τ y : List E) (t : E) : A → A :=
  let pv := eqTable y
  let inst := eqTable k.inst
  let th := (LeanVM.Protocol.Verifier.powers t Verifier.Data.thetaExponents.length).toArray
  each termCount fun j =>
    let w := th.getD j 0
    match termAt j with
    | .wiring a => match slot a with
      | .pins f => flat push τ pv w f
      | .reserved => id
      | .permutationHead => head push n τ pv w
      | .digestLane => digest push τ pv w
    | .outLane l => lane push n inst w l
    | .middle => id
    | .opening r => opening push w (os.getD r noOpening)
    | .stage a s => boundary push w (bfFamily a) (vs.getD a noInput) s
    | .pwClaim => boundary push w .pw (vs.getD 3 noInput) 0

end MldsaGkr.Prover.Linear
