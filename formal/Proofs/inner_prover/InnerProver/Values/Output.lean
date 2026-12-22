import InnerProver.Support.Chains
import InnerProver.Values.Absorb

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Inputs Bridge.SignatureHash
open Bridge.PhysicalKeccak (iw tw)
open LeanVM.Protocol.KeccakGkr (roundsFrom)
open Bridge.BallPrefix Bridge.SamplerStreams

theorem spin_state (a : Array UInt8) (r bank start : Nat) (st : Spin) (b : Nat) :
    (spin a r bank start st b).1 =
      keccakF1600 (if b < a.size/r+1 then mix a r b st.1 else st.1) :=
  Bridge.Sets.joined _

theorem spin_output (a : Array UInt8) (r bank start : Nat) (st : Spin) (b : Nat) :
    (spin a r bank start st b).2.2 = if a.size/r ≤ b then
      emit (spin a r bank start st b).1 r st.2.2 else st.2.2 := by
  unfold spin
  simp only [ge_iff_le,Nat.add_le_add_iff_right]

theorem emit_eq (u : KeccakState) (r : Nat) (a : Array UInt8) :
    emit u r a = a ++ Array.ofFn (n:=r) (fun j => laneByte u j.val) := by
  induction r with
  | zero => simp [emit]
  | succ r ih =>
    unfold emit at *
    rw [List.range'_1_concat, List.foldl_append, ih, Array.ofFn_succ (n:=r)]
    simp

def bytes (s : ShakeStream) (k : Nat) := (s.squeeze k).1.data

theorem bytes_eq (s : ShakeStream) (k : Nat) :
    (bytes s k).toList = prefixBytes s k := (squeeze_parts s k).1

@[simp] theorem bytes_size (s : ShakeStream) (k : Nat) : (bytes s k).size = k := by
  rw [← Array.length_toList, bytes_eq, length_prefixBytes]

theorem bytes_get (u : KeccakState) (r k t : Nat) (hr : r = 168 ∨ r = 136) (ht : t < k) :
    (bytes ⟨u,r,0⟩ k)[t]! = laneByte (blockState u (t/r)) (t%r) := by
  rw [← squeeze_byte u r k t hr ht]
  let s : ShakeStream := ⟨u,r,0⟩
  have h : t < (bytes s k).size := by simpa using ht
  rw [getElem!_pos (bytes _ _) _ h, getElem!_pos (s.squeeze k).1 t h]; rfl

theorem emit_block (u : KeccakState) (r k : Nat) (hr : r = 168 ∨ r = 136) :
    emit (blockState u k) r (bytes ⟨u,r,0⟩ (k*r)) = bytes ⟨u,r,0⟩ ((k+1)*r) := by
  rw [emit_eq]
  apply array_eq (by simp [Nat.add_mul])
  intro t ht
  simp only [Array.size_append, Array.size_ofFn, bytes_size] at ht
  rw [read_append _ _ _ (by simpa using ht), bytes_size, bytes_get u r ((k+1)*r) t hr (by
    rw [Nat.add_mul,one_mul]; exact ht)]
  split
  · next h => exact bytes_get _ _ _ _ hr h
  · have sub : t-k*r < r := by omega
    rw [getElem!_pos _ _ (by simpa using sub), Array.getElem_ofFn,
      show t/r = k by rcases hr with rfl|rfl <;> omega,
      show t%r = t-k*r by rcases hr with rfl|rfl <;> omega]

def runSpin (a : Array UInt8) (r bank start : Nat) (w : Words) (k : Nat) :=
  (List.range' 0 k).foldl (spin a r bank start) (Vector.replicate 25 0,w,#[])

theorem spin_succ (a : Array UInt8) (r bank start : Nat) (w : Words) (k : Nat) :
    runSpin a r bank start w (k+1) = spin a r bank start (runSpin a r bank start w k) k := by
  unfold runSpin
  rw [List.range'_1_concat, List.foldl_append, Nat.zero_add]; rfl

theorem initial {a : Array UInt8} {r : Nat} (h : Fits r a) (bank start : Nat) (w : Words) :
    let run := runSpin a r bank start w
    shakeInit r (BytesToBits ⟨a⟩) = ⟨(run (a.size/r+1)).1,r,0⟩ ∧ (run (a.size/r)).2.2 = #[] := by
  intro run
  let m := BytesToBits ⟨a⟩
  have state (k : Nat) (le : k ≤ a.size/r+1) :
      (run k).1 = (List.range' 0 k).foldl (step m (8*r)) (Vector.replicate 25 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show run (k+1) = spin a r bank start (run k) k from spin_succ ..,
        spin_state, ite_eq_left (by omega), mix_eq h _ (by omega), ih (by omega),
        List.range'_1_concat, List.foldl_append, Nat.zero_add]
      rfl
  constructor
  · rw [init_eq]
    dsimp only
    rw [frame_size h, Nat.mul_div_cancel_left _ (by rcases h.1 with rfl|rfl <;> decide),
      state _ le_rfl, List.range_eq_range']
  · suffices ∀ k ≤ a.size/r, (run k).2.2 = #[] from this _ le_rfl
    intro k le
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show run (k+1) = spin a r bank start (run k) k from spin_succ ..,
        spin_output, ite_eq_right (by omega), ih (by omega)]

theorem squeeze_blocks {a : Array UInt8} {r : Nat} (h : Fits r a) (bank start : Nat) (w : Words)
    (k : Nat) :
    let run := runSpin a r bank start w
    let st := run (a.size/r+k+1)
    let s := shakeInit r (BytesToBits ⟨a⟩)
    st.1 = blockState s.state k ∧ st.2.2 = bytes s ((k+1)*r) := by
  intro run st s
  obtain ⟨ini,emp⟩ := initial h bank start w
  let u := (run (a.size/r+1)).1
  change s = (⟨u,r,0⟩ : ShakeStream) at ini
  dsimp only [st]
  rw [ini]
  change (run _).1 = blockState u k ∧ _
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [show run (a.size/r+0+1) = spin a r bank start (run (a.size/r)) (a.size/r) from spin_succ ..,
      spin_output, ite_eq_left le_rfl, emp]
    have E := emit_block u r 0 h.1
    rw [zero_mul, show bytes ⟨u,r,0⟩ 0 = #[] by rw [← Array.toList_inj, bytes_eq]; rfl] at E
    rw [show spin a r bank start (run (a.size/r)) (a.size/r) = run (a.size/r+1) from (spin_succ ..).symm]
    exact E
  | succ k ih =>
    let j := a.size/r+k+1
    rw [show run (a.size/r+(k+1)+1) = spin a r bank start (run j) j from spin_succ ..,
      spin_output, ite_eq_left (by dsimp [j]; omega), spin_state, ite_eq_right (by dsimp [j]; omega)]
    dsimp only [j]
    rw [ih.1,ih.2]
    exact ⟨rfl, emit_block u r (k+1) h.1⟩

theorem sponge_bytes {a : Array UInt8} {bank r : Nat} (w : Words) (start count k : Nat)
    (hb : bank < 20) (hr : (if bank < 16 then 168 else 136) = r)
    (h : Fits r a) (hc : count = a.size/r+k+1) :
    (sponge w bank start count a).2 = bytes (shakeInit r (BytesToBits ⟨a⟩)) ((k+1)*r) := by
  rw [sponge_fold _ _ _ _ _ hb, hr, hc]
  exact (squeeze_blocks h bank start w k).2

end MldsaGkr.Prover.Values
