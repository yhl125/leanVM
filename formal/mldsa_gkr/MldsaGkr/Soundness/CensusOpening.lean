import MldsaGkr.Soundness.Census

namespace MldsaGkr.Census

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Sound

/-- The level changes only after a parsed query. A challenge leaves no pending charge. -/
def openingFees (s : Schedule p) : Nat → List Op → List Nat
  | _,[] => []
  | i,o::os => (o.boundary.map (levelCost s i)).getD 0 ::
      openingFees s (i+(if o=.query then 1 else 0)) os

@[simp] theorem fees_length (s : Schedule p) (i) (os : List Op) : (openingFees s i os).length = os.length := by
  induction os generalizing i <;> simp [openingFees, *]

theorem fees_append (s : Schedule p) (i) (xs ys : List Op) :
    openingFees s i (xs++ys) = openingFees s i xs ++ openingFees s (i+xs.count .query) ys := by
  induction xs generalizing i with
  | nil => simp [openingFees]
  | cons x xs ih =>
    simp only [List.cons_append,openingFees,ih,List.count_cons]
    by_cases hx : x=.query <;> simp [hx,beq_iff_eq,Nat.add_left_comm,Nat.add_comm]

theorem fee_reads (s : Schedule p) (i n) : openingFees s i (reads n) = List.replicate n 2 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (2 :: ·) ih

private def weightOf (w : Weight) (x : Cursor) := (x.lastWork.map (w · x.numerator)).getD 0

private theorem current_total (w) (x : Cursor) (o os) :
    ((currentRow x o os).map (fun r => w r.work r.numerator)).sum =
      if o.boundary.isNone then weightOf w x else 0 := by
  unfold currentRow weightOf
  cases x.lastWork <;> cases o.boundary <;> simp

theorem charge_scan (s : Schedule p) (w : Weight) (x : Cursor) (os : List Op) (total : Nat) :
    total + ((rowsFrom s x os).map (fun r => w r.work r.numerator)).sum =
      (scan w os (x.fees.take os.length ++ openingFees s
        (x.level + ((os.take x.fees.length).count .query)) (os.drop x.fees.length))
        (total,weightOf w x)).1 := by
  induction os generalizing x total with
  | nil => simp [rowsFrom,scan]
  | cons o os ih =>
    obtain ⟨fs,i,prev,num⟩ := x
    simp only [rowsFrom,List.map_append,List.sum_append,current_total]
    cases fs with
    | nil =>
      simp only [List.take_nil,List.length_nil,List.take_zero,List.count_nil,Nat.add_zero,
        List.drop_zero,List.nil_append,openingFees,scan,List.zip_cons_cons,List.foldl_cons]
      rw [←Nat.add_assoc,ih]
      cases ho : o.boundary with
      | none => simp [Cursor.next,step,weightOf,ho,scan]
      | some g =>
        have ne : o≠.query := by rintro rfl; contradiction
        simp [Cursor.next,step,weightOf,ho,ne,scan]
    | cons f fs =>
      simp only [List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.count_cons,
        List.cons_append,scan,List.zip_cons_cons,List.foldl_cons]
      rw [←Nat.add_assoc,ih]
      cases ho : o.boundary <;> by_cases qo : o=.query <;>
        simp_all [Cursor.next,step,weightOf,scan,Op.boundary,Nat.add_comm,Nat.add_left_comm]

abbrev OpeningBill (s : Schedule p) (w : Weight) (i : Nat) (os : List Op) (a : Nat) :=
  Earns w os (openingFees s i os) a

theorem OpeningBill.seq {s : Schedule p} {w i os a ts b} (front : OpeningBill s w i os a)
    (tail : OpeningBill s w (i+os.count .query) ts b) : OpeningBill s w i (os++ts) (a+b) := by
  unfold OpeningBill
  rw [fees_append]
  exact front.append tail

theorem OpeningBill.repeat {s : Schedule p} {w i os a} (no : os.count .query=0)
    (part : OpeningBill s w i os a) (n : Nat) :
    OpeningBill s w i (List.replicate n os).flatten (n*a) := by
  induction n with
  | zero => simpa [OpeningBill,openingFees] using Earns.empty w
  | succ n ih =>
    have next := part.seq (by simpa only [no,Nat.add_zero] using ih :
      OpeningBill s w (i+os.count .query) (List.replicate n os).flatten (n*a))
    simpa only [List.replicate_succ,List.flatten_cons,Nat.succ_mul,Nat.add_comm a] using next

theorem open_reads (s : Schedule p) (w i k) : OpeningBill s w i (reads k) 0 := by
  unfold OpeningBill
  rw [fee_reads]
  exact read w k 2

theorem open_work (s : Schedule p) (w i) {g : Nat} (hg : g≠0) (os : List Op)
    (moves : ∀ x ∈ os, x.boundary=none) (ne : os≠[]) :
    OpeningBill s w i (Fits.workOps g ++ os) (w g (levelCost s i g)) := by
  unfold OpeningBill
  rw [Fits.workOps,ite_eq_right hg,List.singleton_append,openingFees]
  exact pay_moves w (o:=.work g) rfl moves ne (fees_length ..).symm _

theorem open_draws (s : Schedule p) (w i) {g n : Nat} (hg : g≠0) (pos : 0<n) :
    OpeningBill s w i (Fits.workOps g ++ draws n) (w g (levelCost s i g)) := by
  apply open_work s w i hg
  · exact draws_move n
  · simp [draws,Nat.ne_of_gt pos]

theorem open_folds (s : Schedule p) (w i k) :
    OpeningBill s w i (List.replicate k foldOps).flatten (k*w 7 1024) := by
  have group := open_draws s w (i+(reads 4).count .query) (by decide : Whir.foldGrindingBits≠0) (by decide : 0<2)
  have once : OpeningBill s w i foldOps (w 7 1024) := by
    simpa only [foldOps,List.append_assoc,Nat.zero_add,show Whir.foldGrindingBits=7 by decide,
      show ∀ j, levelCost s j 7 = 1024 from fun _ => rfl] using (open_reads s w i 4).seq group
  exact once.repeat (by decide) k

theorem open_rounds (s : Schedule p) (w i k) : OpeningBill s w i (Verifier.rounds 2 k) (k*w 0 2) := by
  have once : OpeningBill s w i (reads 2 ++ [.draw]) (w 0 2) := by
    unfold OpeningBill
    rw [fees_append,fee_reads]
    exact reads_draws w (by decide : 0<2) (by decide : 0<1) 2 0
  exact once.repeat (by decide) k

theorem query_group (s : Schedule p) (w i n : _) (more : Bool) :
    OpeningBill s w i (Fits.workOps Whir.queryGrindingBits ++ draws n ++
      (if more then [.draw,.query] else [.query])) (w 17 (levelCost s i 17)) := by
  rw [List.append_assoc]
  apply open_work s w i (by decide)
  · intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact draws_move n x left
    · cases more <;> simp at right
      all_goals first | subst x; rfl | rcases right with rfl|rfl <;> rfl
  · cases more <;> simp

end MldsaGkr.Census
