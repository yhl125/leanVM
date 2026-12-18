import MldsaGkr.Soundness.GroupRows

namespace MldsaGkr.Census
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol LeanVM.Parameters LeanVM.Protocol.Verifier

/-- Any additive statistic of the pair (work, used numerator). -/
abbrev Weight := Nat → Nat → Nat

def step (w : Weight) (st : Nat × Nat) (event : Op × Nat) : Nat × Nat :=
  match event.1.boundary with
  | some g => (st.1,w g event.2)
  | none => (st.1+st.2,0)

def scan (w : Weight) (ops : List Op) (fees : List Nat) (st : Nat × Nat) :=
  (ops.zip fees).foldl (step w) st

structure Earns (w : Weight) (ops : List Op) (fees : List Nat) (amount : Nat) : Prop where
  length : ops.length = fees.length
  total : ∀ st, (scan w ops fees st).1 = st.1 + amount

theorem Earns.append {w os fs a ts gs b} (x : Earns w os fs a) (y : Earns w ts gs b) :
    Earns w (os++ts) (fs++gs) (a+b) := by
  refine ⟨by simp [x.length,y.length],fun st => ?_⟩
  rw [scan,List.zip_append x.length,List.foldl_append]
  change (scan w ts gs (scan w os fs st)).1 = _
  rw [y.total,x.total,Nat.add_assoc]

theorem Earns.empty (w) : Earns w [] [] 0 := ⟨rfl,fun _ => rfl⟩

theorem Earns.iterate {w os fs a} (x : Earns w os fs a) (n) :
    Earns w (List.replicate n os).flatten (List.replicate n fs).flatten (n*a) := by
  induction n with
  | zero => simpa using Earns.empty w
  | succ n ih =>
    simpa only [List.replicate_succ,List.flatten_cons,Nat.succ_mul,Nat.add_comm a] using x.append ih

theorem Earns.constraintRows {α} {w} {O : α → List Op} {F : α → List Nat} {v : α → Nat}
    (each : ∀ i, Earns w (O i) (F i) (v i)) (xs : List α) :
    Earns w (xs.flatMap O) (xs.flatMap F) ((xs.map v).sum) := by
  induction xs with
  | nil => exact .empty _
  | cons x _ ih => exact (each x).append ih

private theorem move_scan (w : Weight) {os fs} (h : ∀ o ∈ os, o.boundary=none)
    (len : os.length=fs.length) (st : Nat×Nat) :
    scan w os fs st = if os.isEmpty then st else (st.1+st.2,0) := by
  induction os generalizing st fs with
  | nil => simp [scan]
  | cons o os ih =>
    cases fs with
    | nil => simp at len
    | cons f fs =>
      change scan w os fs (step w st (o,f)) = _
      rw [ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)) (by simpa using len)]
      simp [step,h o (by simp)]

theorem pay_moves (w : Weight) {o g} (mark : o.boundary=some g) {os fs}
    (moves : ∀ x ∈ os, x.boundary=none) (ne : os ≠ []) (len : os.length=fs.length) (f : Nat) :
    Earns w (o::os) (f::fs) (w g f) := by
  refine ⟨by simp [len],fun st => ?_⟩
  change (scan w os fs (step w st (o,f))).1=_
  rw [move_scan w moves len]
  simp [ne,step,mark]

theorem draws_move (n) : ∀ x ∈ draws n, x.boundary = none := by
  intro x hx
  obtain rfl := List.eq_of_mem_replicate hx
  rfl

theorem read (w : Weight) (n f) : Earns w (reads n) (List.replicate n f) 0 := by
  induction n with
  | zero => exact .empty _
  | succ n ih =>
    refine ⟨by simp [reads], fun st => ?_⟩
    exact ih.total (st.1, w 0 f)

theorem boundary_draws (w : Weight) {o : Op} {g} (boundary : o.boundary=some g)
    {n} (pos : 0<n) (f d : Nat) :
    Earns w (o :: draws n) (f :: List.replicate n d) (w g f) := by
  exact pay_moves w boundary (draws_move n) (by simp [draws, Nat.ne_of_gt pos])
    (by simp [draws]) f

theorem reads_draws (w : Weight) {k n} (hk : 0<k) (hn : 0<n) (f d) :
    Earns w (reads k ++ draws n) (List.replicate k f ++ List.replicate n d) (w 0 f) := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [reads, List.replicate_succ', List.replicate_succ', List.append_assoc, List.append_assoc]
    simpa only [Nat.zero_add, List.singleton_append, reads] using
      (read w k f).append (boundary_draws w (o:=.read) rfl hn f d)

theorem rounds (w : Weight) {width} (pos : 0<width) (n f) :
    Earns w (Verifier.rounds width n) (Tariff.copies (Verifier.rounds width n) f) (n*w 0 f) := by
  have once := reads_draws w pos (by decide : 0<1) f f
  rw [← List.replicate_add] at once
  simpa only [Verifier.rounds, Tariff.copies, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul, List.length_append, reads, List.length_replicate,
    List.length_singleton, List.flatten_replicate_replicate, show draws 1 = [.draw] by rfl]
    using once.iterate n

/-- A section that begins with a draw consumes the incoming fee. Count its outgoing
fee as well, since the next section starts with a draw. -/
structure Section (w : Weight) (os : List Op) (fs : List Nat) (a : Nat) : Prop where
  length : os.length = fs.length
  total : ∀ st, (scan w (os++[.draw]) (fs++[0]) st).1 = st.1 + st.2 + a

theorem Earns.join {w os fs a ts gs b}
    (x : Earns w (os++[.draw]) (fs++[0]) a) (y : Section w ts gs b) :
    Earns w ((os++ts)++[.draw]) ((fs++gs)++[0]) (a+b) := by
  have len : os.length = fs.length := by simpa using x.length
  refine ⟨by simp [len,y.length], fun st => ?_⟩
  rw [List.append_assoc,List.append_assoc,scan,List.zip_append len,List.foldl_append]
  change (scan w (ts++[.draw]) (gs++[0]) (scan w os fs st)).1 = _
  have hx := x.total st
  rw [scan,List.zip_append len,List.foldl_append] at hx
  change (scan w os fs st).1 + (scan w os fs st).2 = _ at hx
  rw [y.total,hx,Nat.add_assoc]

theorem Section.start {w os fs a n} (pos : 0<n)
    (x : Earns w (os++[.draw]) (fs++[0]) a) :
    Section w (draws n++os) (List.replicate n 0++fs) a := by
  have len : os.length = fs.length := by simpa using x.length
  refine ⟨by simp [len,draws],fun st => ?_⟩
  have eq : (draws n).length=(List.replicate n 0).length := by simp [draws]
  rw [List.append_assoc,List.append_assoc,scan,List.zip_append eq,List.foldl_append]
  change (scan w (os++[.draw]) (fs++[0]) (scan w (draws n) (List.replicate n 0) st)).1 = _
  rw [x.total,move_scan w (draws_move _) eq]
  simp [draws,Nat.ne_of_gt pos]

theorem Section.draw (w : Weight) (n) :
    Section w (draws n) (List.replicate n 0) 0 := by
  refine ⟨by simp [draws],fun st => ?_⟩
  rw [draws,←List.replicate_succ',←List.replicate_succ']
  change (scan w (draws (n+1)) _ _).1 = _
  rw [move_scan w (draws_move _) (by simp [draws])]
  simp [draws]

theorem Earns.more {w os fs a} (x : Earns w os fs a) (endDraw : os.getLast? = some .draw) :
    Earns w (os++[.draw]) (fs++[0]) a := by
  refine ⟨by simp [x.length],fun st => ?_⟩
  rw [←x.total st]
  cases os using List.reverseRecOn with
  | nil => simp at endDraw
  | append_singleton os o =>
    have e : o = .draw := by simpa using endDraw
    subst o
    cases fs using List.reverseRecOn with
    | nil => have h := x.length; simp at h
    | append_singleton fs f =>
      have len : os.length=fs.length := by simpa using x.length
      rw [scan,scan,List.append_assoc,List.append_assoc,List.zip_append len,List.zip_append len,
        List.foldl_append,List.foldl_append]
      exact Nat.add_zero _

theorem lastReads (w : Weight) {k} (pos : 0 < k) (f) :
    Earns w (reads k ++ [.draw]) (List.replicate k f ++ [0]) (w 0 f) :=
  reads_draws w pos (by decide : 0 < 1) f 0

end MldsaGkr.Census
