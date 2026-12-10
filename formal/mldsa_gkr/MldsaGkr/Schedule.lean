import Std

namespace MldsaGkr
/-- Affine interpolation multiplicity, interpolation degree, and auxiliary agreement. -/
abbrev Round := Nat × Nat × Nat
/-- Remaining columns, rate log, fold count, end agreement, queries, and round witnesses. -/
abbrev Level := Nat × Nat × Nat × Nat × Nat × List Round
def jl (N a d : Nat) := N*(a-d)/(a*a-N*d)
def pairs (x : Nat) := x*(x-1)/2
def six (c d e j : Int) :=
  6*c*e*(j+1) + d*j*(j+1)*(2*j+1) - 3*(c+d*e)*j*(j+1)
def foldOK (N d a : Nat) (w : Round) :=
  let (m,D,B) := w
  let M := min D ((m*a-D-1)/d)
  let lists := jl N B (d+1) + 2*jl N (a-1) d
  decide (0 < d ∧ a ≤ N ∧ 0 < m ∧ 0 < M ∧ d+1 < B ∧ B < a ∧
    N*(d+1) < B^2 ∧ N*d < (a-1)^2 ∧ pairs N ≤ 2^128 ∧
    (N : Int) * six m 1 (D+1) (min (m-1) M) < six (m*a-D : Nat) d (D+1) M ∧
    lists ≤ 1024 ∧ D^2*(a-B)^2 + 4*d^2*M^2*D^3*N^2 ≤ (1024-lists)*2^128*(a-B)^2)
def listAt (lv : Level) :=
  let (c,r,k,a,_,_) := lv
  jl (2^(c+r)) (a-k) (2^c-1+k)
def queryOK (N a next t : Nat) :=
  decide ((a-1)^t*2^128 + (t+1)*next*N^t ≤ 2^20*N^t)
def check (first : Bool) (mu rate : Nat) : List Level → Bool
  | [] => false
  | lv :: rest =>
    let (c,r,k,a,t,ws) := lv
    let N := 2^(c+r)
    let d := 2^c-1+k
    let L := listAt lv
    let next := (rest.head?.map listAt).getD 0
    decide (k = (if first then 6 else 4) ∧ mu = c+k ∧ rate = r ∧ 1 ≤ r ∧
      c+r ≤ 64 ∧ 1 ≤ k ∧ k ≤ 2^c ∧ d+3 ≤ a-k+1 ∧ a ≤ N ∧ (a-k)^2 > N*d ∧ ws.length = k ∧
      0 < t ∧ t ≤ N ∧
      pairs L * mu ≤ 2^18) &&
    queryOK N a next t && (List.range' 1 (t-1)).all (fun u => !queryOK N a next u) &&
    (!first || decide (L ≤ 166 ∧ 513*L ≤ 2^16)) &&
    ws.zipIdx.all (fun (w,j) => foldOK N d (a-k+j+1) w) &&
    (if c ≤ 5 then rest.isEmpty else check false c (r+k-(if first then 3 else 1)) rest)


abbrev depth (n : Nat) := (max 16 n.nextPowerOfTwo).log2

structure Schedule (p : Nat) where
  levels : List Level

def Schedule.ℓ₀ {p : Nat} (s : Schedule p) := (s.levels.head?.map listAt).getD 0

def Checked (p : Nat) (s : Schedule p) : Prop :=
  check true (16+p) 1 s.levels = true

def Hdr (n p : Nat) : Prop :=
  (n+p*2^32).toUInt64 = (n ||| (p*2^32)).toUInt64

theorem depth_ge (n : Nat) : 4 ≤ depth n :=
  (Nat.le_log2 (by lia)).mpr (Nat.le_max_left ..)

end MldsaGkr
