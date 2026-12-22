import InnerProver.Pack.Raw

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Lemmas.ZEncoding
open MatrixRows (plane)
open MatrixRows (candidate_bits)

theorem inlineByte (v : Array UInt8) (u b : Nat) (hb : b < 23) :
    (candidate (tripleAt v u)).testBit b = v[3*u+b/8]!.toNat.testBit (b%8) := by
  have e := candidate_bits (tripleAt v u) b hb
  refine e.trans ?_
  rcases show b/8 = 0 ∨ b/8 = 1 ∨ b/8 = 2 by omega with h|h|h <;> rw [h] <;> rfl

theorem stream_index (r : Nat) (hr : r < 8192) :
    ∃ s : Fin 16, ∃ u < 512, r = 512*s.val+u :=
  ⟨⟨r/512,by omega⟩,r%512,by omega,by simp; omega⟩

namespace Layout
variable {P : Nat} {g : Records.Stack P} {i : Fin P} {x : Signed} {p : Position} {d : Decoded}

theorem candidate_pin (h : Layout g i x p d) : Equations g i .matrixCandidate := by
  rintro r b ⟨hr,live,hb⟩
  obtain ⟨s,u,hu,rfl⟩ := stream_index r hr
  have rem : (512*s.val+u)%512 = u := by omega
  have quot : (512*s.val+u)/512 = s.val := by omega
  rw [rem] at live
  let j := 3*(u%56)+b/8
  let q := 24*(u%56)+b
  have m := h.matrix s (u/56) (by omega) j (by dsimp [j]; omega) (b%8) (by omega)
  have off : sampleBit s (u/56) j (b%8) =
      64*(if u/56 < 5 then iw (8*s.val+u/56+1) (q/64) else term s (q/64))+q%64 := by
    have l : j/8 = q/64 := by dsimp [j,q]; omega
    have k : 8*(j%8)+b%8 = q%64 := by dsimp [j,q]; omega
    simp only [sampleBit,sampleWord,tap,span,first,blockSlot,s.isLt,ite_true,l,k,
      show u/56+1 < 6 ↔ u/56 < 5 by omega,Nat.add_assoc]
  rw [off,show u/56*168+j = 3*u+b/8 by dsimp [j]; omega] at m
  obtain ⟨_,v⟩ := h.values
  dsimp only [Family.pins,WireSource.read]
  rw [rem,quot,h.primary _ _ _ hr (by change b < 32; omega),xa_val _ _ _ s u hu,
    split_bit _ _ (tested_lt v s u),ite_eq_left hb,tested,ite_eq_left live,Nat.mul_comm 336,
    (v.matrix.getC s ⟨u,live⟩).1,inlineByte _ _ _ hb]
  exact m.symm

theorem matrix_count (h : Layout g i x p d) : Equations g i .matrixCounter := by
  rintro r b ⟨hr,hb⟩
  obtain ⟨s,u,hu,rfl⟩ := stream_index r hr
  have ordEq := (h.xa_fields s u hu).2.1
  have read := bitValue_testBit (fun j => rowCol g i .xa (512*s.val+u) (23+j)) 9 b hb
  unfold MatrixRows.ord at ordEq
  rw [ordEq] at read
  dsimp only [Family.pins]
  rw [show (512*s.val+u)%512 = u by omega]
  by_cases z : u = 0
  · rw [ite_eq_left z]
    refine read.symm.trans ?_
    rw [z,show xaCount (stream d.rho s) 0 = 0 from rfl,Nat.zero_testBit]; rfl
  · rw [ite_eq_right z,show 512*s.val+u-1 = 512*s.val+(u-1) by omega]
    refine read.symm.trans ?_
    change _ = (MatrixRows.out (rowCol g i .xa (512*s.val+(u-1))) "nxt")[b]!
    rw [(h.xa_fields s (u-1) (by omega)).2.2.2,bits_get _ _ _ hb,show u-1+1 = u by omega]

theorem challenge_count (h : Layout g i x p d) : Equations g i .challengeCounter := by
  rintro r b ⟨hr,hb⟩
  have e := (h.sc_fields r hr).2.1
  have read := bitValue_testBit (fun j => rowCol g i .sc r (8+j)) 6 b hb
  unfold BallChoices.counter at e
  rw [e] at read
  dsimp only [Family.pins]
  by_cases z : r = 0
  · rw [ite_eq_left z]
    refine read.symm.trans ?_
    rw [z,scCount,Nat.zero_testBit]; rfl
  rw [ite_eq_right z]
  refine read.symm.trans ?_
  change _ = (BallChoices.portSampleChallenge (rowCol g i .sc (r-1)) "nxt")[b]!
  rw [(h.sc_fields (r-1) (by omega)).2.2.2,bits_get _ _ _ hb,show r-1+1 = r by omega]

theorem byte_pin (h : Layout g i x p d) : Equations g i .challengeByte := by
  rintro r b ⟨hr,hb⟩
  obtain ⟨_,v⟩ := h.values
  have e := (h.sc_fields r (by omega)).1
  have read := bitValue_testBit (rowCol g i .sc r) 8 b hb
  unfold BallChoices.indexByte at e
  have sz : p.ball.size = 272 := by rw [v.ball.stream,bytes_size]
  have live : 8+r < p.ball.size := by omega
  have tv : trialByte p r = p.ball[8+r]!.toNat := by simp [trialByte,Array.getD,live,getElem!_pos]
  rw [e,tv] at read
  dsimp only [Family.pins]
  refine read.symm.trans ?_
  by_cases early : r < 128
  · rw [ite_eq_left early,ite_eq_left early]
    have m := h.ball 0 (by decide) (8+r) (by omega) b hb
    rw [Nat.zero_mul,Nat.zero_add] at m
    exact m.symm
  · rw [ite_eq_right early,ite_eq_right early]
    have m := h.ball 1 (by decide) (r-128) (by omega) b hb
    rw [show 1*136+(r-128) = 8+r by omega] at m
    exact m.symm

theorem sign_pin (h : Layout g i x p d) : Equations g i .signBit := by
  rintro r b ⟨hr,rfl⟩
  obtain ⟨_,v⟩ := h.values
  have m := h.ball 0 (by decide) (r/8) (by omega) (r%8) (by omega)
  rw [Nat.zero_mul,Nat.zero_add,sampleBit,sampleWord,show r/8/8 = 0 by omega,
    show 8*(r/8%8)+r%8 = r by omega] at m
  dsimp only [Family.pins,WireSource.read]
  rw [h.primary _ _ _ (by change r < 64; omega) (by decide)]
  change (selection p r).testBit 8 = _
  rw [(selection_bits v r).2,ite_eq_right (by decide),ite_eq_left (by decide),sign_bit p r hr]
  exact m.symm

end Layout

end MldsaGkr.Prover.Pack
