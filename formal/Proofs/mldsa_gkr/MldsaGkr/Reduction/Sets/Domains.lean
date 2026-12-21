import MldsaGkr.Bridge.Sets.Products
import MldsaGkr.Reduction.ProductDescent
import MldsaGkr.Reduction.Sets.Rows

namespace MldsaGkr.Reduction.Sets
open Bridge.Sets MLDSA.Spec Rows Rows.Parametric
open ProductDescent (Tree tables rowTable)

variable (p : Params) {P : Nat}

def rowLog : Tree → Nat
  | .xa => matrixLog p | .sc => 9 | .hd => 7
  | .ah => matrixLog p-1 | .sj => 6 | .rd => 11

def select (em eff active h : Bool) : Tree → Bool
  | .xa => em | .sc => eff | .hd => active | .ah | .sj => true | .rd => h

def mask : Tree → Nat × Nat × Nat
  | .xa => (p.k*p.l,512,336)
  | .sc => (1,512,264)
  | .hd => (1,128,p.ω)
  | .ah => (1,2^(matrixLog p-1),256*(p.k*p.l))
  | .sj => (1,64,p.τ)
  | .rd => (1,2048,256*p.k)

theorem domain_order (em eff active h : Bool) :
    tables.map rowTable = [.xa,.sc,.hd,.ah,.sj,.rd] ∧
    tables.map (rowLog p) = [matrixLog p,9,7,matrixLog p-1,6,11] ∧
    tables.map (mask p) = masks p ∧
    tables.map (select em eff active h) = selectors em eff active h := ⟨rfl,rfl,rfl,rfl⟩

abbrev Input : Tree → Type
  | .xa => Fin (p.k*p.l) × Fin 336
  | .sc => Fin 264
  | .hd => Fin 128
  | .ah => Fin (p.k*p.l) × Fin 256
  | .sj => Fin p.τ
  | .rd => Fin p.k × Fin 256

abbrev finite (t : Tree) : Fintype (Input p t) := by cases t <;> unfold Input <;> infer_instance

def offset : (t : Tree) → Input p t → Nat
  | .xa => fun x => 512*x.1.val+x.2.val
  | .sc => fun x => x.val
  | .hd => fun x => x.val
  | .ah => fun x => 256*x.1.val+x.2.val
  | .sj => fun x => x.val
  | .rd => fun x => 256*x.1.val+x.2.val

def parse : (t : Tree) → Nat → Option (Input p t)
  | .xa, r => if h : r/512 < p.k*p.l ∧ r%512 < 336 then
      some (⟨_,h.1⟩,⟨_,h.2⟩) else none
  | .sc, r => if h : r < 264 then some ⟨_,h⟩ else none
  | .hd, r => if h : r < 128 then some ⟨_,h⟩ else none
  | .ah, r => if h : r/256 < p.k*p.l then some (⟨_,h⟩,⟨r%256,by omega⟩) else none
  | .sj, r => if h : r < p.τ then some ⟨_,h⟩ else none
  | .rd, r => if h : r/256 < p.k then some (⟨_,h⟩,⟨r%256,by omega⟩) else none

theorem offset_lt (hp : Wide p) (t : Tree) (x : Input p t) : offset p t x < 2^rowLog p t := by
  rcases hp with rfl|rfl <;> cases t <;>
    simp [offset,rowLog,matrixLog,p65,p87] at * <;> omega

theorem parse_offset (t : Tree) (x : Input p t) : parse p t (offset p t x) = some x := by
  cases t <;> simp only [offset,parse] <;> refine (dite_eq_left ?_).trans ?_
  all_goals first
    | rfl
    | omega
    | apply congrArg some; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem offset_parse {t : Tree} {r : Nat} {x : Input p t} (h : parse p t r = some x) :
    offset p t x = r := by
  cases t <;> simp only [Input,parse] at h x <;> split at h <;> cases h <;>
    simp only [offset] <;> omega

variable (g : Stack P)

-- These are the normalized ports. In a selected matrix row the ninth ordinal bit is zero.
def tokenAt : (t : Tree) → Fin P × Input p t → Option (Token p P)
  | .xa => fun x =>
    let v := position g x.1
    if matrixOn p v x.2.1 x.2.2 then some (source x.1 x.2.1 (xa p v x.2.1 x.2.2)) else none
  | .sc => fun x =>
    let v := position g x.1
    if ballOn p v x.2.val then some (pairToken p x.1 2 (rank p v x.2.val) (sampleByte p v x.2.val)) else none
  | .hd => fun x =>
    if x.2.val < p.ω then (tag p (position g x.1) x.2).map fun a => pairToken p x.1 3 a.1 a.2 else none
  | .ah => fun x => some (target p (position g x.1) x.1 x.2.1 x.2.2)
  | .sj => fun x => some (pairToken p x.1 2 x.2.val (index (sj p (position g x.1) x.2.val)).val)
  | .rd => fun x =>
    if rd p (position g x.1) (256*x.2.1.val+x.2.2.val) 23 then some (pairToken p x.1 3 x.2.1 x.2.2) else none

def tokens (t : Tree) :=
  letI := finite p t
  selected (tokenAt p g t)

theorem token_domains :
    tokens p g .xa = matrixKeys p g ∧ tokens p g .sc = ballKeys p g ∧
    tokens p g .hd = hintKeys p g ∧ tokens p g .ah = outputKeys p g ∧
    tokens p g .sj = indexKeys p g ∧ tokens p g .rd = flagKeys p g :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def emit (t : Tree) (i : Fin P) (r : Nat) :=
  (parse p t r).bind fun x => tokenAt p g t (i,x)

theorem outside_mask (hp : Wide p) (t : Tree) (i : Fin P) (r : Nat)
    (off : inside (mask p t) r = false) : emit p g t i r = none := by
  have mv := mask_values p hp r
  simp only [masks,List.map_cons,List.map_nil,List.cons.injEq] at mv
  obtain ⟨xa,sc,hd,ah,sj,rd,_⟩ := mv
  cases t <;> simp only [mask,xa,sc,hd,ah,sj,rd,live] at off
  all_goals replace off := of_decide_eq_false off
  all_goals
    simp only [emit,parse]
    split
    · first | omega | simp only [Option.bind_some,tokenAt,ite_eq_right (show ¬r < p.ω by omega)]
    · rfl

theorem matrix_ordinal {p : Params} {v : View} (hp : Wide p) (c : Cubes p v)
    (s u : Nat) (hs : s < streams p) (hu : u < 336) (on : matrixOn p v s u) :
    (word (xa p v s u) 23 9) % 256 = word (xa p v s u) 23 9 := by
  unfold matrixOn at on
  dsimp only at on
  rw [(matrix_ports _ (Bridge.ConstraintWiring.accepts_of_pointwise _ _
    (c.xaRows s (hs.trans_le (allocation hp).1) u (by omega)))).1] at on
  simp only [List.cons.injEq,decide_eq_true_eq,and_true] at on
  exact Nat.mod_eq_of_lt on.2

-- The matrix port drops the top ordinal bit. All hint rows use the same endpoints.
def portToken : (t : Tree) → Fin P × Input p t → Option (Token p P)
  | .xa => fun x =>
    let v := position g x.1
    let a := xa p v x.2.1 x.2.2
    if matrixOn p v x.2.1 x.2.2 then
      some { source x.1 x.2.1 a with ordinal := ⟨word a 23 9 % 256,by omega⟩ }
    else none
  | .hd => fun x =>
    let v := position g x.1
    (entry ((hintProgram p v x.2).read (hd p v x.2) 16).2).map fun a => pairToken p x.1 3 a.1 a.2
  | .sc => tokenAt p g .sc
  | .ah => tokenAt p g .ah
  | .sj => tokenAt p g .sj
  | .rd => tokenAt p g .rd

def rowToken (t : Tree) (i : Fin P) (r : Nat) :=
  if inside (mask p t) r then (parse p t r).bind fun u => portToken p g t (i,u) else none

-- The six selectors refer to the actual row ports, even before the row checks.
theorem selector_at (hp : Wide p) (t : Tree) (i : Fin P) (r : Nat) :
    let v := position g i
    let active := if h : r < 128 then
        (port "active" ((hintProgram p v ⟨r,h⟩).read (hd p v ⟨r,h⟩) 16).2).headD false
      else false
    (rowToken p g t i r).isSome = (inside (mask p t) r &&
      select (decide (matrixOn p v (r/512) (r%512))) (decide (ballOn p v r))
        active (rd p v r 23) t) := by
  dsimp only
  unfold rowToken
  split
  · rename_i on
    rw [on, Bool.true_and]
    have mv := mask_values p hp r
    simp only [masks,List.map_cons,List.map_nil,List.cons.injEq] at mv
    obtain ⟨ma,mb,mc,md,me,mf,_⟩ := mv
    have le : p.ω ≤ 128 := by rcases hp with rfl|rfl <;> decide
    cases t <;> simp only [mask,ma,mb,mc,md,me,mf,live,decide_eq_true_eq] at on
    all_goals
      simp (disch := omega) only [parse,select,dite_eq_left,Option.bind_some,portToken,tokenAt,
        entry,Nat.div_add_mod]
      simp [apply_ite Option.isSome]
  · rename_i off
    rw [Bool.eq_false_iff.mpr off]
    rfl

private theorem truncation (i : Fin P) (s : Fin (p.k*p.l)) (a : Col)
    (h : word a 23 9 % 256 = word a 23 9) :
    { source (p := p) i s a with ordinal := ⟨word a 23 9 % 256,by omega⟩ } = source i s a := by
  have e : (⟨word a 23 9 % 256,by omega⟩ : Fin 512) = (source (p := p) i s a).ordinal :=
    Fin.ext h
  rw [e]

theorem port_eq (hp : Wide p) (t : Tree) (i : Fin P) (r : Nat)
    (c : Cubes p (position g i)) (w : LinearBits p (position g i)) :
    rowToken p g t i r = emit p g t i r := by
  unfold rowToken
  split
  · rename_i on
    unfold emit
    cases he : parse p t r with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      have addr := offset_parse p he
      cases t
      case xa =>
        simp only [portToken,tokenAt]
        split
        · rename_i sel
          exact congrArg some (truncation p i _ _ (matrix_ordinal hp c _ _ x.1.isLt x.2.isLt sel))
        · rfl
      case hd =>
        have le : p.ω ≤ 128 := by rcases hp with rfl|rfl <;> decide
        rw [← addr,offset,mask,one_block _ _ _ le (by decide),live,decide_eq_true_eq] at on
        simp only [portToken,tokenAt,hint_program w,ite_eq_left on,tag]
      all_goals rfl
  · exact (outside_mask p g hp t i r (Bool.eq_false_iff.mpr (by assumption))).symm

def kind : Tree → Fin 4
  | .xa | .ah => 1 | .sc | .sj => 2 | .hd | .rd => 3

theorem token_kind (t : Tree) {x : Token p P} (h : x ∈ tokens p g t) : x.kind = kind t := by
  let _ := finite p t
  obtain ⟨a,ha⟩ := mem_selected.mp h
  clear h
  cases t
  case hd =>
    simp only [tokenAt] at ha
    split at ha
    · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp ha
      subst x
      rfl
    · cases ha
  all_goals
    simp only [tokenAt] at ha
    try split at ha
    all_goals cases ha
  all_goals rfl

end MldsaGkr.Reduction.Sets
