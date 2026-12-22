import InnerProver.Pack.Counters

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open MatrixRows (plane)

theorem byte_bits (v : Array UInt8) (j : Nat) (hj : j < 8*v.size) :
    Zone.byteBit v j = (BytesToBits ⟨v⟩)[j]! := by
  rw [get_bytesToBits _ _ hj]
  unfold Zone.byteBit
  rw [getElem!_pos v _ (by omega),getElem!_pos (⟨v⟩ : Bytes) _ (show j/8 < v.size by omega)]
  rfl

theorem field_byte (x : Signed) (i b : Nat) (hi : i < 2420) (hb : b < 8) :
    Zone.byteBit x.sig.toArray (8*i+b) = x.sig[i]!.toNat.testBit b := by
  rw [Zone.byteBit,show (8*i+b)/8 = i by omega,show (8*i+b)%8 = b by omega,
    getElem!_pos _ _ (by simpa using hi),getElem!_pos x.sig i hi]
  rfl

namespace Layout
variable {P : Nat} {g : Records.Stack P} {i : Fin P} {x : Signed} {p : Position} {d : Decoded}

theorem pk_bit (h : Layout g i x p d) (j : Nat) (hj : j < 10496) :
    plane g i (770048+j) = (BytesToBits (pk x))[j]! :=
  (h.area .pk hj (by decide)).trans (byte_bits x.pk.toArray j (by simpa using hj))

theorem sig_bit (h : Layout g i x p d) (j : Nat) (hj : j < 19360) :
    plane g i (524288+j) = (BytesToBits (sig x))[j]! :=
  (h.area .sig hj (by decide)).trans (byte_bits x.sig.toArray j (by simpa using hj))

theorem response (h : Layout g i x p d) : Equations g i .responseBits := by
  rintro r b ⟨hr,hb⟩
  obtain ⟨j,f,rfl⟩ := cut r hr
  obtain ⟨_,v⟩ := h.values
  let t := 4608*j.val+18*f.val+b
  have e : answer p (256*j.val+f.val) =
      bitValue (fun l => (BytesToBits ((sig x).extract 32 2336))[4608*j.val+18*f.val+l]!) 18 := by
    rw [(cut_get _ _ _).2.2,v.z]
    exact congrArg Int.toNat (v.fips.raw j f)
  change plane g i (columnOffset .zd (256*j.val+f.val) b) =
    plane g i (524288+(256+18*(256*j.val+f.val)+b))
  rw [h.primary .zd _ b hr hb,h.sig_bit _ (by omega)]
  change (answer p _).testBit b = _
  rw [e,bitValue_testBit _ _ _ hb]
  change (BytesToBits ((sig x).extract 32 (32+2304)))[t]! = _
  rw [bytesToBits_extract _ 32 2304 t (by rw [show (sig x).size = 2420 from x.sig.size_toArray]; decide)
    (by dsimp [t]; omega),show 8*32+t = 256+18*(256*j.val+f.val)+b by dsimp [t]; omega]

theorem high (h : Layout g i x p d) : Equations g i .highBits := by
  rintro r b ⟨hr,hb⟩
  obtain ⟨j,f,rfl⟩ := cut r hr
  obtain ⟨_,v⟩ := h.values
  let t := 6*(256*j.val+f.val)+b
  have sz : p.digits.size = 768 := by rw [v.digits]; exact digits_size _
  have a : plane g i (1318912+t) = (BytesToBits ⟨p.digits⟩)[t]! :=
    (h.area .digits (j:=t) (by change t < 6144; dsimp [t]; omega) (by decide)).trans
      (byte_bits _ _ (by rw [sz]; dsimp [t]; omega))
  dsimp only [Family.pins,WireSource.read]
  rw [a,v.digit j f ⟨b,hb⟩,h.output _ _ hr,(rd_eval v j f).2,Int.toNat_natCast,value_bit]

theorem endpoint (h : Layout g i x p d) : Equations g i .hintEndpoint := by
  rintro r b ⟨hr,hb⟩
  have e : plane g i (524288+(8*(2416+r)+b)) = _ :=
    (h.area .sig (j:=8*(2416+r)+b) (by change _ < 19360; omega) (by decide)).trans
      (field_byte x _ _ (by omega) hb)
  dsimp only [Family.pins,WireSource.read]
  rw [h.primary _ _ _ (by decide) (by change _ < 32; omega),e]
  change (ends x).testBit (8*r+b) = _
  rw [he_bits x _ (by omega),Hints.byteCol,show (8*r+b)/8 = r by omega,show (8*r+b)%8 = b by omega,
    ← end_byte x _ hr]
  have e' : ∀ (a : Bytes) (j : Nat), j < 4 → (Hints.endpoints a)[j]! = Hints.endpoint a j := by
    intro a j lt; interval_cases j <;> simp [Hints.endpoints,getElem!_pos]
  rw [e' _ _ hr]

theorem index_pin (h : Layout g i x p d) : Equations g i .hintIndex := by
  rintro r b ⟨hr,hr',hb⟩
  dsimp only [Family.pins]
  split
  · next lt =>
    rw [Nat.mod_eq_of_lt lt] at hr'
    dsimp only [WireSource.read]
    have e : plane g i (524288+(8*(2336+r)+b)) = _ :=
      (h.area .sig (j:=8*(2336+r)+b) (by change _ < 19360; omega) (by decide)).trans
        (field_byte x _ _ (by omega) hb)
    rw [h.primary _ _ _ lt (by change _ < 48; omega),e,hd_fields,ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left,cur,ite_eq_left hr']
  · next ge =>
    by_cases hz : r = 128
    · subst r
      simp only [ite_true,WireSource.read]
      rw [h.primary _ _ _ (by decide) (by change _ < 48; omega),
        hd_fields,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
      simp [prev]
    · rw [ite_eq_right hz]
      dsimp only [WireSource.read]
      rw [h.primary _ _ _ (by change _ < 128; omega) (by change _ < 48; omega),
        hd_fields,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,
        h.primary _ _ _ (by change _ < 128; omega) (by change _ < 48; omega),
        hd_fields,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,
        cur,ite_eq_left (by omega),prev,show 2335+(r-128) = 2336+(r-129) by omega]
      simp only [Bool.and_eq_true,decide_eq_true_eq,ite_eq_left (show 0 < r-128 ∧ r-128 < 80 by omega)]

theorem message (h : Layout g i x p d) : Equations g i .messagePrefix := by
  rintro r b ⟨hr,_⟩
  change plane g i (1783296+r) = (if 16 ≤ r ∧ r < 272 then WireSource.bit (2396160+(r-16)) else WireSource.zero).read g i
  have e : plane g i (1783296+r) = if r < 272 then Zone.byteBit (#[0,0] ++ x.msg.toArray) r
      else false := h.area .padded hr (by decide)
  rw [e]
  by_cases inside : 16 ≤ r ∧ r < 272
  · rw [ite_eq_left inside,WireSource.read,ite_eq_left inside.2]
    have a : plane g i (2396160+(r-16)) = Zone.byteBit x.msg.toArray (r-16) :=
      h.area .msg (by change r-16 < 256; omega) (by decide)
    rw [a,Zone.byteBit,Zone.byteBit,SignatureHash.read_append _ _ _ (by simp; omega),
      ite_eq_right (by simp; omega),show (r-16)/8 = r/8-2 by omega,show (r-16)%8 = r%8 by omega]
    rfl
  rw [ite_eq_right inside,WireSource.read]
  split
  · next lt =>
    rw [Zone.byteBit,SignatureHash.read_append _ _ _ (by simp; omega),ite_eq_left (by simp; omega)]
    rcases show r/8 = 0 ∨ r/8 = 1 by omega with a|a <;> rw [a] <;> simp [getElem!_pos]
  · rfl

end Layout

end MldsaGkr.Prover.Pack
