import InnerProver.Values.Loops

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Inputs Bridge.SignatureHash
open Bridge.PhysicalKeccak (iw tw)
open LeanVM.Protocol.KeccakGkr (roundsFrom)

def frame (a : Array UInt8) (r : Nat) :=
  let x := a.push 31 ++ Array.replicate ((a.size/r+1)*r-a.size-1) 0
  x.set! (x.size-1) (x[x.size-1]! ||| 128)

def lane (a : Array UInt8) (o : Nat) (u : UInt64) :=
  (List.range' 0 8).foldl (fun v j => v ^^^ (a[o+j]!.toUInt64 <<< (8*j).toUInt64)) u

def mix (a : Array UInt8) (r b : Nat) (u : KeccakState) :=
  (List.range' 0 (r/8)).foldl (fun state l =>
    state.set! l (lane (frame a r) (b*r+8*l) state[l]!)) u

def emit (u : KeccakState) (r : Nat) (a : Array UInt8) :=
  (List.range' 0 r).foldl (fun acc j => acc.push (laneByte u j)) a

abbrev Spin := KeccakState × Words × Array UInt8

def spin (a : Array UInt8) (r bank start : Nat) (st : Spin) (b : Nat) : Spin :=
  let t := if bank < 16 then 8*bank+b else slot (start+b)
  let u := if b < a.size/r+1 then mix a r b st.1 else st.1
  let mid := roundsFrom 0 12 u
  let ws := (List.range' 0 25).foldl (fun w l =>
    (w.set! (iw t l) u[l]!).set! (iw t (25+l)) mid[l]!) st.2.1
  let y := roundsFrom 12 12 mid
  (y, ws, if b+1 ≥ a.size/r+1 then emit y r st.2.2 else st.2.2)

theorem id_forIn {α : Type} (xs : List Nat) (a : α)
    (f : Nat → α → Id (ForInStep α)) (g : α → Nat → α)
    (eq : ∀ i x, f i x = pure (.yield (g x i))) :
    forIn xs a f = (pure (xs.foldl g a) : Id α) := by
  rw [show f = fun i x => pure (.yield (g x i)) from funext fun i => funext (eq i)]
  exact List.forIn_pure_yield_eq_foldl (fun i x => g x i) a

theorem sponge_fold (w : Words) (bank start count : Nat) (a : Array UInt8) (hb : bank < 20) :
    sponge w bank start count a =
    let r := if bank < 16 then 168 else 136
    let st := (List.range' 0 count).foldl (spin a r bank start) (Vector.replicate 25 0,w,#[])
    ((List.range' 0 25).foldl (fun out l => out.set! (tw bank l) st.1[l]!) st.2.1, st.2.2) := by
  let r := if bank < 16 then 168 else 136
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  simp only [sponge, Std.Legacy.Range.forIn_eq_forIn_range', length, List.forIn_pure_yield_eq_foldl,
    pure_bind, ite_eq_left hb]
  rw [id_forIn (List.range' 0 count) _ _ (spin a r bank start)]
  · rfl
  intro b st
  unfold spin mix lane emit laneByte frame
  dsimp [r]
  split_ifs <;> rfl

end MldsaGkr.Prover.Values
