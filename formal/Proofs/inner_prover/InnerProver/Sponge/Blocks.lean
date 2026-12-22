import InnerProver.Sponge.Local

namespace MldsaGkr.Prover.Sponge
open Bridge.StatementTree Bridge.StatementHeap
open Bridge.SignatureHash (top read_append)
open Bridge.PhysicalKeccak (tw)

theorem extract_get (a : Wire) (k i : Nat) (hi : i < k) (hk : k ≤ a.size) :
    (a.extract 0 k)[i]! = a[i]! := by
  rw [getElem!_pos _ _ (by simp;omega), Array.getElem_extract, getElem!_pos a i (by omega)]
  simp

theorem stream_get (r : Nat → UInt64) (e k j : Nat) (hk : k < 17) (hj : j < 8) :
    (stream r e)[8*k+j]! = byteLE (r (tw e k)) j := by
  have hr : 136 ≤ rate e := by unfold rate; split <;> decide
  rw [getElem!_pos _ _ (by rw [stream_size];omega)]
  simp only [stream,Array.getElem_ofFn,Bridge.SignatureHash.laneByte]
  simp only [show (8*k+j)/8=k by omega,show (8*k+j)%8=j by omega]
  rw [getElem!_pos (term r e) k (by omega),term,Vector.getElem_ofFn]
  rfl

theorem bytes_stream (r : Nat → UInt64) (e k : Nat) (hk : k < 8) :
    packLE (fun j => ((stream r e).extract 0 64)[8*k+j]!) = r (tw e k) := by
  apply word_ext
  intro j hj
  rw [byte_pack _ _ hj, extract_get _ _ _ (by omega) (by
    rw [stream_size,rate]; split <;> decide), stream_get r e k j (by omega) hj]

theorem bytes_raw (a : Wire) (r : Nat → UInt64) (base k : Nat)
    (h : ∀ j < 8, peek r (8*base+(8*k+j)) = a[8*k+j]!) :
    packLE (fun j => a[8*k+j]!) = r (base+k) := by
  apply word_ext
  intro j hj
  rw [byte_pack _ _ hj,← h _ hj,peek_at _ _ _ _ hj]

private theorem shifted (j : Nat) (hj : j < 8) :
    byteLE 31 j = (if j = 0 then 31 else 0) ∧
    byteLE top j = (if j = 7 then 128 else 0) ∧ byteLE 0 j = 0 ∧
    byteLE 0x1f0000 j = (if j = 2 then 31 else 0) := by
  interval_cases j <;> decide

def word (a : Wire) (k : Nat) := packLE fun j => a[8*k+j]!

private theorem aligned {e : Nat} {a : Wire} {n : Nat} (he : 16 ≤ e) (hu : e < 20)
    (h : a.size = 8*n) (space : n+1 < 17*(a.size/136+1)) {b l : Nat} (hb : b < a.size/136+1) :
    chunk e a b l = if 17 ≤ l then 0 else if 17*b+l < n then word a (17*b+l)
      else if 17*b+l = n then 31 else if 17*b+l+1 = 17*(a.size/136+1) then top else 0 := by
  have hr : rate e = 136 := ite_eq_right (by omega)
  have hc : blocks e a = a.size/136+1 := by rw [blocks,hr]
  have room : a.size+1 < blocks e a*rate e := by rw [hr,hc];omega
  by_cases hl : 17 ≤ l
  · simp [chunk,hc,hr,hl,show ¬l < 17 by omega]
  rw [ite_eq_right hl,chunk,ite_eq_left ⟨by omega,by rw [hr];omega⟩]
  apply word_ext
  intro j hj
  obtain ⟨one,last,zero,_⟩ := shifted j hj
  rw [byte_pack _ _ hj,padded_byte room (by rw [hc,hr];omega),hr,hc,
    suffix,ite_eq_left hu,show b*136+8*l+j=8*(17*b+l)+j by omega]
  unfold word
  split_ifs <;> first
    | omega
    | rw [byte_pack _ _ hj]
    | rw [zero]
    | (rw [one]; split <;> first | rfl | omega)
    | (rw [last]; split <;> first | rfl | omega)

theorem tr_data {r : Nat → UInt64} {x : Signed} {d : Wire} (a : Raw r x d)
    {b : Nat} (hb : b < 10) (l : Nat) :
    chunk 16 x.pk.toArray b l =
    if l ≥ 17 then 0 else if 17*b+l < 164 then r (12032+(17*b+l))
    else if b = 9 ∧ l = 11 then 31 else if b = 9 ∧ l = 16 then top else 0 := by
  rw [aligned (n:=164) (by decide) (by decide) x.pk.size_toArray (by rw [Vector.size_toArray]; decide)
    (by rw [Vector.size_toArray];omega),Vector.size_toArray]
  split
  · rfl
  split
  · exact bytes_raw _ _ _ _ (fun j hj => a.pk _ (by omega))
  · split_ifs <;> first | rfl | omega

theorem ball_data {r : Nat → UInt64} {x : Signed} {d : Wire} (a : Raw r x d) (l : Nat) :
    chunk 19 (challenge x) 0 l =
    if l < 4 then r (8192+l) else if l = 4 then 31 else if l = 16 then top else 0 := by
  have h : (challenge x).size = 8*4 := by simp [challenge]
  rw [aligned (n:=4) (by decide) (by decide) h (by rw [h];decide) (by rw [h];decide), h, Nat.mul_zero, Nat.zero_add]
  by_cases lt : l < 4
  · rw [ite_eq_right (by omega),ite_eq_left lt,ite_eq_left lt]
    apply bytes_raw
    intro j hj
    rw [challenge,extract_get _ _ _ (by omega) (by simp),a.sig _ (by omega)]
  · split_ifs <;> first | rfl | omega

theorem check_data {r : Nat → UInt64} {x : Signed} {d : Wire} (a : Raw r x d) (hd : d.size = 768)
    {b : Nat} (hb : b < 7) (l : Nat) :
    chunk 18 (checkInput (stream r 17) d) b l =
    if l ≥ 17 then 0 else if 17*b+l < 8 then r (tw 17 (17*b+l))
    else if 17*b+l < 104 then r (20608+(17*b+l-8))
    else if 17*b+l = 104 then 31 else if b = 6 ∧ l = 16 then top else 0 := by
  have h := check_size r hd
  rw [aligned (n:=104) (by decide) (by decide) h (by rw [h];decide) (by rw [h];omega),h]
  split
  · rfl
  let k := 17*b+l
  have len : ((stream r 17).extract 0 64).size = 64 := by rw [Array.size_extract,stream_size];rfl
  by_cases lo : k < 8
  · rw [ite_eq_left (by change k < 104;omega),ite_eq_left lo,← bytes_stream r 17 k lo]
    apply Bridge.StatementLeaf.pack_congr
    intro j hj
    rw [checkInput,read_append _ _ _ (by rw [len,hd];omega),len,ite_eq_left (by omega)]
  rw [ite_eq_right lo]
  split
  · apply word_ext
    intro j hj
    rw [word,byte_pack _ _ hj,checkInput,read_append _ _ _ (by rw [len,hd];omega),len,
      ite_eq_right (by omega),show 8*(17*b+l)+j-64=8*(17*b+l-8)+j by omega,
      ← a.digits _ (by omega), peek_at _ _ _ _ hj]
  · split_ifs <;> first | rfl | omega

theorem check_out {r : Nat → UInt64} {x : Signed} {d : Wire} (p : Local r x d)
    {l : Nat} (hl : l < 4) : r (tw 18 l) = r (8192+l) := by
  apply word_ext
  intro j hj
  have h := congrArg (fun a : Wire => a[8*l+j]!) p.equal
  change ((stream r 18).extract 0 32)[8*l+j]! = (challenge x)[8*l+j]! at h
  rw [extract_get _ _ _ (by omega) (by rw [stream_size];decide),stream_get _ _ _ _ (by omega) hj,
    challenge,extract_get _ _ _ (by omega) (by simp), ← p.raw.sig _ (by omega),
    peek_at _ _ _ _ hj] at h
  exact h


private theorem tag_byte (e : Nat) (he : e < 16) (j : Nat) (hj : j < 8) :
    byteLE (Bridge.SamplerStreams.matrixTag e) j =
      if j < 2 then (#[(e%4).toUInt8,(e/4).toUInt8])[j]! else if j = 2 then 31 else 0 := by
  have h : ∀ s : Fin 16, ∀ b : Fin 8,
      byteLE (Bridge.SamplerStreams.matrixTag s.val) b.val =
        if b.val < 2 then (#[(s.val%4).toUInt8,(s.val/4).toUInt8])[b.val]!
        else if b.val = 2 then 31 else 0 := by decide +kernel
  exact h ⟨e,he⟩ ⟨j,hj⟩

theorem matrix_data {r : Nat → UInt64} {x : Signed} {d : Wire} (a : Raw r x d)
    {e : Nat} (he : e < 16) (l : Nat) :
    chunk e (seed x e) 0 l = if l < 4 then r (12032+l) else if l = 4 then
      Bridge.SamplerStreams.matrixTag e else if l = 20 then top else 0 := by
  have sz : (seed x e).size = 34 := by simp [seed]
  have hr : rate e = 168 := ite_eq_left he
  have hc : blocks e (seed x e) = 1 := by rw [blocks,sz,hr]
  have len : (x.pk.toArray.extract 0 32).size = 32 := by simp
  by_cases hl : l < 21
  · rw [chunk,ite_eq_left ⟨by omega,by rw [hr];omega⟩]
    apply word_ext
    intro j hj
    obtain ⟨_,last,zero,_⟩ := shifted j hj
    rw [byte_pack _ _ hj,padded_byte (by rw [sz,hc,hr];decide) (by rw [hr,hc];omega),
      hr,hc,sz,suffix,ite_eq_left (show e < 20 by omega),Nat.zero_mul,Nat.zero_add]
    by_cases h : l < 4
    · rw [ite_eq_left (by omega),ite_eq_left h,seed,read_append _ _ _ (by rw [len];omega),len,
        ite_eq_left (by omega), extract_get _ _ _ (by omega) (by simp),← a.pk _ (by omega),peek_at _ _ _ _ hj]
    rw [ite_eq_right h]
    by_cases eq : l = 4
    · subst l
      rw [ite_eq_left rfl,tag_byte _ he _ hj]
      by_cases pre : j < 2
      · rw [ite_eq_left (by omega),ite_eq_left pre,seed,read_append _ _ _ (by
          simp only [len,show (#[(e%4).toUInt8,(e/4).toUInt8] : Wire).size = 2 from rfl];omega),len,ite_eq_right (by omega),
          show 8*4+j-32=j by omega]
      split_ifs <;> first | rfl | omega
    rw [ite_eq_right eq]
    split_ifs <;> first | omega | rw [zero] | (rw [last]; split <;> first | rfl | omega)
  · simp [chunk,hr,hl,show ¬l < 4 by omega, show l ≠ 4 by omega,show l ≠ 20 by omega]

theorem mu_data {r : Nat → UInt64} {x : Signed} {d : Wire} (a : Raw r x d) (l : Nat) :
    chunk 17 (muInput x (stream r 16)) 0 l = if l < 8 then r (tw 16 l)
      else if l < 13 then r (27864+(l-8)) ^^^ (if l = 12 then 0x1f0000 else 0)
      else if l = 16 then top else 0 := by
  have sz := mu_size x r
  have hr : rate 17 = 136 := rfl
  have hc : blocks 17 (muInput x (stream r 16)) = 1 := by rw [blocks,sz,hr]
  have len : ((stream r 16).extract 0 64).size = 64 := by rw [Array.size_extract,stream_size];rfl
  have more : ((#[0,0] : Wire) ++ x.msg.toArray).size = 34 := by simp
  by_cases hl : l < 17
  · rw [chunk,ite_eq_left ⟨by omega,by rw [hr];omega⟩]
    apply word_ext
    intro j hj
    obtain ⟨_,last,zero,tag⟩ := shifted j hj
    rw [byte_pack _ _ hj,padded_byte (by rw [sz,hc,hr];decide) (by rw [hr,hc];omega),
      hr,hc,sz,show suffix 17 = 31 by rfl,Nat.zero_mul,Nat.zero_add,muInput,Array.append_assoc]
    by_cases h : l < 8
    · rw [ite_eq_left (by omega),ite_eq_left h,read_append _ _ _ (by rw [len,more];omega),
        len,ite_eq_left (by omega),extract_get _ _ _ (by omega) (by rw [stream_size];decide),
        stream_get _ _ _ _ (by omega) hj]
    rw [ite_eq_right h]
    by_cases he : l < 13
    · rw [ite_eq_left he,byte_xor _ _ _ hj,← peek_at r _ _ _ hj,a.prefixBytes _ (by omega)]
      have off : 8*l+j-64=8*(l-8)+j := by omega
      by_cases pre : 8*l+j < 98
      · rw [ite_eq_left pre,ite_eq_left (by omega),read_append _ _ _ (by rw [len,more];omega),
          len,ite_eq_right (by omega),off]
        split
        · rw [tag,ite_eq_right (by omega),UInt8.xor_zero]
        · rw [zero,UInt8.xor_zero]
      rw [ite_eq_right pre,ite_eq_right (by omega : ¬8*(l-8)+j<34),
        ite_eq_left (by omega : l = 12),tag,UInt8.zero_xor]
      split_ifs <;> first | rfl | omega
    rw [ite_eq_right he]
    split_ifs <;> first | omega | rw [zero] | (rw [last]; split <;> first | rfl | omega)
  · simp [chunk,hr,hl,show ¬l < 8 by omega,show ¬l < 13 by omega,show l ≠ 16 by omega]

end MldsaGkr.Prover.Sponge
