import MldsaGkr.Soundness.CensusWhir

namespace MldsaGkr.Census

variable {p : Nat}
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol MldsaGkr.Proof.Opening
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped ENNReal
set_option maxHeartbeats 1800000

private theorem ring_sum (w : Weight) (p l b : Nat) :
    classWeight w (ringPrices p l b) =
      w 15 (rootFee p (max b l)) + w 13 (2*max b l) + w 13 (4*max b l) := by
  have mono : Monotone pairs := by
    intro a b h
    unfold pairs
    gcongr
  rw [max_comm b l]
  have choose (n : Nat) : n.choose 2 = pairs n := Nat.choose_two_right n
  simp [classWeight, ringPrices, rootFee, choose, ← mono.map_max, Nat.add_assoc]

/-- Transcript order and compressed repetitions give the same census for every choice
of statistic on work and numerator. The WHIR induction admits every checked witness list. -/
theorem census_eq {s : Schedule p} (lo : 4≤p) (hs : Checked p s) (b) (w : Weight) :
    ((occurrences s b).map (fun r => w r.work r.numerator)).sum = classWeight w (prices s b) := by
  let pre := prefixOps p
  let fs := frontCosts p (max b s.ℓ₀)
  let opening := whirOps (16+p) 0 (config s)
  let initial := (0,w 0 0)
  have len : fs.length=pre.length := frontCosts_length lo _
  have full : fullOps s = pre ++ ([Op.draw]++opening) := List.append_assoc ..
  have flen : fs.length ≤ (fullOps s).length := by rw [full,len,List.length_append]; lia
  have count : ((fullOps s).take fs.length).count .query=0 := by rw [full,len,List.take_left]; exact prefix_queries hs
  have cut : (fullOps s).drop fs.length = [Op.draw]++opening := by rw [full,len,List.drop_left]
  have input := charge_scan s w (first s b) (fullOps s) 0
  change 0 + ((occurrences s b).map _).sum =
    (scan w (fullOps s) (fs.take (fullOps s).length ++ openingFees s
      (0+((fullOps s).take fs.length).count .query) ((fullOps s).drop fs.length)) initial).1 at input
  simp only [Nat.zero_add,List.take_of_length_le flen,count,cut] at input
  have head := prefix_bill w lo (max b s.ℓ₀)
  have whir := levels_weight s w (done:=0) (i:=0) (List.drop_zero (l:=s.levels))
    (by simpa only [Checked,Nat.sub_zero] using hs : check true (16+p-0) 1 s.levels = true)
  have bill := (head.append whir).total initial
  rw [input,prices,classWeight_append,classWeight_append,ring_sum]
  simpa only [fullOps,pre,fs,initial,opening,List.append_assoc,List.singleton_append,
    Nat.zero_add,Nat.add_assoc] using! bill

theorem transcript_sum {s : Schedule p} (lo : 4≤p) (hs : Checked p s) (b) :
    transcriptSum s b = S s b := census_eq lo hs b (fun _ amount => amount)

theorem occurrence_class {s : Schedule p} (lo : 4≤p) (hs : Checked p s) {b r}
    (mem : r ∈ occurrences s b) :
    ∃ c ∈ prices s b, c.work=r.work ∧ c.numerator=r.numerator ∧ 0<c.repetitions := by
  classical
  let w : Weight := fun g v => if g=r.work ∧ v=r.numerator then 1 else 0
  by_contra missing
  have zero : classWeight w (prices s b) = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    by_cases same : c.work=r.work ∧ c.numerator=r.numerator
    · have no : c.repetitions=0 := by
        by_contra nonzero
        exact missing ⟨c,hc,same.1,same.2,Nat.pos_of_ne_zero nonzero⟩
      simp [no]
    · simp [w,same]
  have none := (census_eq lo hs b w).trans zero
  have one : 1 ∈ (occurrences s b).map (fun r => w r.work r.numerator) :=
    List.mem_map.mpr ⟨r,mem,by simp [w]⟩
  exact absurd (List.sum_eq_zero_iff.mp none 1 one) (by decide)

theorem occurrence_discount {s : Schedule p} (lo : 4≤p) (hs : Checked p s) {b r}
    (mem : r ∈ occurrences s b) :
    2⁻¹ ^ min r.work 64 * rawError r.numerator ≤ ε s b := by
  obtain ⟨c,inClass,g,num,_⟩ := occurrence_class lo hs mem
  rw [←g,←num]
  apply le_iSup_of_le c
  exact le_iSup_of_le inClass le_rfl

end MldsaGkr.Census
