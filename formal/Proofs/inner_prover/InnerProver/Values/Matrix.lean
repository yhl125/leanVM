import InnerProver.Values.Streams

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs
open Bridge.RejectionPrefix

abbrev MState := Words × Poly × Poly
abbrev Scan := Poly × Poly × Nat

def sampleStep (v : Array UInt8) (st : Scan) (i : Nat) : Scan :=
  let t := tripleAt v i
  let out := st.2.1.push (candidate t)
  match decode t with
  | none => (st.1,out,st.2.2)
  | some x => (if st.2.2 < 256 then st.1.push x.val else st.1, out, st.2.2+1)

def matrixStep (rho : Bytes) (st : MState) (s : Nat) : Option MState := do
  let (w,v) := sponge st.1 s 0 6 (rho.data ++ #[(s%4).toUInt8,(s/4).toUInt8])
  let y := (List.range' 0 336).foldl (sampleStep v) (st.2.1,st.2.2,0)
  guard (256 ≤ y.2.2)
  return (w,y.1,y.2.1)

theorem matrix_fold (rho : Bytes) (w : Words) :
    matrixSamples w rho = (List.range' 0 16).foldlM (matrixStep rho) (w,#[],#[]) := by
  have length (k : Nat) : ([:k] : Std.Legacy.Range).size = k := by simp
  simp only [matrixSamples,Std.Legacy.Range.forIn_eq_forIn_range',length,bind_pure_comp]
  rw [option_forIn _ _ _ (matrixStep rho)]
  · exact id_map _
  intro s st
  let v := (sponge st.1 s 0 6 (rho.data ++ #[(s%4).toUInt8,(s/4).toUInt8])).2
  rw [pure_forIn _ _ _ (sampleStep v)]
  · simp only [matrixStep, bind_pure_comp, Functor.map_map, Option.bind_eq_bind, Option.bind_some, v]
  intro i scan
  cases e : decode (tripleAt v i) <;>
    simp only [sampleStep,e] <;> unfold tripleAt at e <;> dsimp only [v] at e <;>
    rw [e] <;> split_ifs <;> rfl

private def scanned (a c : Poly) (xs : List Triple) : Scan :=
  let hits := xs.filterMap decode
  (a ++ ((hits.take 256).map ZMod.val).toArray,
   c ++ (xs.map candidate).toArray, hits.length)

private theorem scan_one (a c : Poly) (xs : List Triple) (v : Array UInt8) (i : Nat) :
    sampleStep v (scanned a c xs) i = scanned a c (xs ++ [tripleAt v i]) := by
  unfold sampleStep scanned
  simp only [List.filterMap_append, List.map_append]
  cases e : decode (tripleAt v i) with
  | none => simp [e]
  | some y =>
    by_cases h : (xs.filterMap decode).length < 256
    · have take : ((xs.filterMap decode) ++ [y]).take 256 = xs.filterMap decode ++ [y] :=
        List.take_of_length_le (by simp; omega)
      simp [e, h, take, List.take_of_length_le (Nat.le_of_lt h)]
    · simp [e, h, List.take_append_of_le_length (Nat.le_of_not_lt h)]

private theorem scan_done (s : ShakeStream) (a c : Poly) :
    (List.range' 0 336).foldl (sampleStep (bytes s (3*336))) (a,c,0) =
      scanned a c (triples s 336) := by
  let xs := triples s 336
  have size : xs.length = 336 := triples_size ..
  let P (k : Nat) (v : Scan) := v = scanned a c (xs.take k)
  suffices P 336 ((List.range' 0 336).foldl (sampleStep (bytes s (3*336))) (a,c,0)) by
    simpa only [P, List.take_of_length_le size.le] using this
  apply loop (n:=336) (f:=sampleStep (bytes s (3*336))) 0 (a,c,0) P
  · simp [P,scanned]
  intro j v hv
  have hj : j.val < xs.length := by rw [size]; exact j.isLt
  have atj : xs[j.val] = tripleAt (bytes s (3*336)) j.val := by
    rw [← getElem!_pos xs _ hj]; exact triples_at s 336 j j.isLt
  simp only [P, Nat.zero_add] at hv ⊢
  rw [hv,scan_one,← atj,List.take_concat_get']

def recordsA (rho : Bytes) (s : Fin 16) :=
  (((acceptedPrefix (stream rho s) 336).take 256).map ZMod.val).toArray

def recordsC (rho : Bytes) (s : Fin 16) :=
  ((triples (stream rho s) 336).map candidate).toArray

def Chunks (width : Nat) (rows : Fin 16 → Poly) (k : Nat) (a : Poly) : Prop :=
  a.size = k*width ∧ ∀ s : Fin 16, s.val < k → ∀ j < width,
    a[s.val*width+j]! = (rows s)[j]!

private theorem extend (width : Nat) (rows : Fin 16 → Poly) (s : Fin 16)
    (a : Poly) (p : Chunks width rows s.val a) (hs : (rows s).size = width) :
    Chunks width rows (s.val+1) (a ++ rows s) := by
  refine ⟨by simp [p.1,hs,Nat.add_mul], ?_⟩
  intro i hi j hj
  by_cases e : i = s
  · subst i
    rw [Bridge.SignatureHash.read_append _ _ _ (by rw [p.1,hs]; omega),p.1,
      ite_eq_right (by omega),Nat.add_sub_cancel_left]
  · have lt : i.val < s.val := by omega
    have b := Nat.mul_le_mul_right width (show i.val+1 ≤ s.val by omega)
    rw [Nat.add_mul, one_mul] at b
    rw [Bridge.SignatureHash.read_append _ _ _ (by rw [p.1]; omega),p.1,ite_eq_left (by omega)]
    exact p.2 i lt j hj

structure MatrixValues (rho : Bytes) (a c : Poly) : Prop where
  matrix : Chunks 256 (recordsA rho) 16 a
  candidates : Chunks 336 (recordsC rho) 16 c

theorem matrix_done {x : Signed} {d : Decoded} (h : Accepted x d) (w : Words) :
    ∃ st, matrixSamples w d.rho = some st ∧ MatrixValues d.rho st.2.1 st.2.2 := by
  have len : d.rho.size = 32 := by
    rw [h.rho,ByteArray.size_extract,show (pk x).size = 1312 from x.pk.size_toArray]; rfl
  rw [matrix_fold]
  let P (k : Nat) (st : MState) :=
    Chunks 256 (recordsA d.rho) k st.2.1 ∧ Chunks 336 (recordsC d.rho) k st.2.2
  suffices ∃ st, (List.range' 0 16).foldlM (matrixStep d.rho) (w,#[],#[]) = some st ∧ P 16 st by
    obtain ⟨st,e,ha,hc⟩ := this
    exact ⟨st,e,ha,hc⟩
  apply loopM (n:=16) (f:=matrixStep d.rho) 0 (w,#[],#[]) P
  · simp [P,Chunks]
  intro s st prev
  have enough : 256 ≤ (acceptedPrefix (stream d.rho s) 336).length := h.matrix _ _
  have ha : (recordsA d.rho s).size = 256 := by
    simp [recordsA,Nat.min_eq_left enough]
  have hc : (recordsC d.rho s).size = 336 := by simp [recordsC,triples_size]
  simp only [matrixStep,Nat.zero_add,matrix_bytes d.rho len s,scan_done]
  unfold acceptedPrefix at enough
  simp only [scanned]
  have ok (p : Prop) [Decidable p] (v : MState) (hp : p) (hv : P (s.val+1) v) :
      ∃ z, (do guard p; pure v : Option MState) = some z ∧ P (s.val+1) z :=
    ⟨v,by simp [guard,hp],hv⟩
  apply ok
  · exact enough
  exact ⟨extend _ _ s _ prev.1 ha,extend _ _ s _ prev.2 hc⟩

theorem rho_len {x : Signed} {d : Decoded} (h : Accepted x d) : d.rho.size = 32 := by
  rw [h.rho,ByteArray.size_extract,show (pk x).size = 1312 from x.pk.size_toArray]; rfl

theorem MatrixValues.getA {x : Signed} {d : Decoded} {a c : Poly} (m : MatrixValues d.rho a c)
    (h : Accepted x d) (r j : Fin 4) (f : Fin 256) :
    a[(4*r.val+j.val)*256+f.val]! = d.a r f j := by
  let s : Fin 16 := ⟨4*r.val+j.val, by omega⟩
  have e : stream d.rho s = matrixStream d.rho r j := by
    unfold stream
    congr 1 <;> apply Fin.ext <;> simp only [s] <;> omega
  have enough := h.matrix r j
  have read := m.matrix.2 s s.isLt f f.isLt
  rw [recordsA,e,getElem!_pos _ f.val (by simp [Nat.min_eq_left enough]),
    List.getElem_toArray,List.getElem_map,List.getElem_take] at read
  unfold Decoded.a samples
  rw [rejNTTPoly_prefix d.rho (rho_len h) r j enough f]
  exact read

theorem MatrixValues.getC {rho : Bytes} {a c : Poly} (m : MatrixValues rho a c)
    (s : Fin 16) (j : Fin 336) :
    c[s.val*336+j.val]! = candidate (tripleAt (bytes (stream rho s) (3*336)) j.val) ∧
    c[s.val*336+j.val]! < 2^23 := by
  rw [m.candidates.2 s s.isLt j j.isLt, recordsC, ← triples_at _ _ _ j.isLt,
    getElem!_pos _ _ (by simp [triples_size]), List.getElem_toArray, List.getElem_map,
    getElem!_pos (triples _ _) _ (by simp [triples_size])]
  exact ⟨rfl,candidate_bound _⟩

theorem hits_bound (s : ShakeStream) (j : Nat) (hj : j ≤ 336) :
    (acceptedPrefix s j).length < 512 := by
  have b := List.length_filterMap_le decode (triples s j)
  rw [triples_size] at b
  unfold acceptedPrefix; omega

end MldsaGkr.Prover.Values
