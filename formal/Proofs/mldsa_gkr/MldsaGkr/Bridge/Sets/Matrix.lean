import MldsaGkr.Bridge.Sets.Products

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec Rows Rows.Parametric RejectionPrefix
open MatrixRows (tripleAt candidate prefix_step prefix_tail)

variable {p : Params} {v : View} {P : Nat} {g : Stack P}

theorem counts (hp : Wide p) (rounds : Rounds p v) (h : Samplers p v)
    (r : Fin p.k) (j : Fin p.l) (u : Nat) (hu : u ≤ 336) :
    word (xa p v (stream p r j) u) 23 9 = (acceptedPrefix (matrixInit p v r j) u).length := by
  have hs := stream_lt p r j
  suffices word (xa p v (stream p r j) u) 23 9 ≤ u ∧
      word (xa p v (stream p r j) u) 23 9 = (acceptedPrefix (matrixInit p v r j) u).length from this.2
  induction u with
  | zero =>
    have start : word (xa p v (stream p r j) 0) 23 9 = 0 := copied (h.reset _ hs)
    exact ⟨start.le,start⟩
  | succ u ih =>
    obtain ⟨bound,prev⟩ := ih (by omega)
    have ports := matrix_ports _ (h.matrixRows _ (hs.trans_le (allocation hp).1) u (by omega))
    have step := copied ((h.link _ hs u (by omega)).trans ports.2)
    have inc := Bool.toNat_le (decide (word (xa p v (stream p r j) u) 0 23 < q))
    rw [step, Nat.mod_eq_of_lt (by omega), h.candidates _ hs u hu,
      triple_eq hp rounds r j (h.matrix r j) u hu, prefix_step, List.length_append, ← prev]
    let t := tripleAt (matrixInit p v r j) u
    have dec : decode t = if candidate t < q then some (candidate t : Zq) else none := rfl
    rw [dec]
    by_cases small : candidate t < q <;>
      simp [small, ← show t = tripleAt (matrixInit p v r j) u from rfl] <;> omega

def accepted (p : Params) (v : View) (a : Lattice.Parametric.Cells p) : Int :=
  word (ah p v a.val) 0 23

theorem matrix_rank (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (rounds : Rounds p (position g i)) (h : Samplers p (position g i))
    (r : Fin p.k) (j : Fin p.l) (f : Fin 256) :
    let v := position g i
    ∃ pre post : List Zq, pre.length = f.val ∧
      acceptedPrefix (matrixInit p v r j) 336 =
        pre ++ (accepted p v (Lattice.Parametric.cell p r j f) : Zq) :: post := by
  let v := position g i
  let s := matrixInit p v r j
  let a := word (ah p v (address (stream p r j) f)) 0 23
  have hs := stream_lt p r j
  obtain ⟨u,hu,on,ord,eq⟩ := matrix_match hp cap prod i ⟨_,hs⟩ f
  change word (xa p v (stream p r j) u) 0 23 = a at eq
  change word (xa p v (stream p r j) u) 23 9 = f.val at ord
  unfold matrixOn at on
  dsimp only at on
  rw [(matrix_ports _ (h.matrixRows _ (hs.trans_le (allocation hp).1) u (by omega))).1] at on
  simp only [List.cons.injEq, decide_eq_true_eq, and_true] at on
  have small : a < q := eq ▸ on.1
  rw [counts hp rounds h r j u hu.le] at ord
  rw [h.candidates _ hs u hu,triple_eq hp rounds r j (h.matrix r j) u hu] at eq
  have dec : decode (tripleAt s u) = some (a : Zq) := by
    change (if candidate (tripleAt s u) < q then some (candidate (tripleAt s u) : Zq) else none) = _
    rw [eq,ite_eq_left small]
  obtain ⟨tail,he⟩ := prefix_tail s (u+1) 336 hu
  refine ⟨acceptedPrefix s u,tail,ord,?_⟩
  change acceptedPrefix s 336 = acceptedPrefix s u ++ ((a : Int) : Zq) :: tail
  simpa [prefix_step s u,dec] using he

theorem matrix_input (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (rounds : Rounds p (position g i)) (h : Samplers p (position g i))
    (r : Fin p.k) (j : Fin p.l) :
    let v := position g i
    n ≤ (acceptedPrefix (matrixInit p v r j) 336).length ∧
    ∀ f, (accepted p v (Lattice.Parametric.cell p r j f) : Zq) =
      (Lattice.Parametric.samples p (rho p v) r j).get f := by
  let s := matrixInit p (position g i) r j
  have enough : n ≤ (acceptedPrefix s 336).length := by
    obtain ⟨pre,post,len,he⟩ := matrix_rank hp cap prod i rounds h r j 255
    rw [he,List.length_append,List.length_cons,len]
    change 256 ≤ 255 + (post.length+1)
    omega
  refine ⟨enough,?_⟩
  intro f
  obtain ⟨pre,post,len,he⟩ := matrix_rank hp cap prod i rounds h r j f
  dsimp only [s] at enough
  unfold matrixInit at he enough
  let init := shakeInit 168 (BytesToBits (seed p (position g i) r j))
  change _ = (Vector.ofFn fun i : Fin n => (rejectionSample init #[])[i.val]!)[f.val]
  rw [Vector.getElem_ofFn,rejection_prefix _ 336 enough,
    getElem!_pos _ _ (by simp [Nat.min_eq_left enough]; exact f.isLt)]
  have get := congrArg (fun l : List Zq => l[f.val]!) he
  rw [getElem!_pos (acceptedPrefix init 336) f.val (Nat.lt_of_lt_of_le f.isLt enough)] at get
  rw [List.getElem_toArray, List.getElem_take, get, ← len]
  simp [getElem!_pos,List.getElem_append_right]

-- The actual integer operand read by the pointwise gate is the canonical sample.
theorem matrix_entry (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (rounds : Rounds p (position g i)) (h : Samplers p (position g i))
    (r : Fin p.k) (j : Fin p.l) (f : Fin 256) :
    let v := position g i
    accepted p v (Lattice.Parametric.cell p r j f) =
      ((Lattice.Parametric.samples p (rho p v) r j).get f).val := by
  have hs := stream_lt p r j
  obtain ⟨u,hu,on,_,eq⟩ := matrix_match hp cap prod i ⟨_,hs⟩ f
  have val := (output_range _ _ (h.matrixRows _ (hs.trans_le (allocation hp).1) u (by omega))
    on eq.symm).2.2.2
  dsimp only
  rw [← (matrix_input hp cap prod i rounds h r j).2 f, accepted, Int.cast_natCast]
  exact congrArg Int.ofNat val.symm

end MldsaGkr.Bridge.Sets
