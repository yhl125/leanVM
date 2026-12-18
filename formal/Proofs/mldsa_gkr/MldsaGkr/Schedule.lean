import LeanVM.Protocol.Whir.Params.Deployed

namespace MldsaGkr
open LeanVM.Protocol.Whir.Params

/-- Variables after folding, rate, folds, agreement, queries and the Johnson witness (e,s). -/
abbrev Level := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def levelCert (v : Level) : Cert :=
  let (k,r,_,_,_,e,s) := v
  ⟨k,r,e,s⟩

def levelConfig (v : Level) : LeanVM.Parameters.Whir.Level :=
  let (_,r,f,_,t,_) := v
  ⟨f,r,t⟩

def pairs (x : Nat) := x*(x-1)/2

def listAt (v : Level) := listOf (levelCert v)

structure Price where
  numerator : Nat
  work : Nat
  repetitions : Nat

def Price.margin (r : Price) := r.numerator ≤ 2^(min r.work 64 + 64)

def queryPrice (N a t next : Nat) :=
  let den := N^t
  (2^192*(a-1)^t+den-1)/den + (t+1)*next

def foldPrice (lv : Level) :=
  2 * listAt lv + 2^(lv.2.2.1-1) * (levelCert lv).excHi

/-- The plain fold charge includes the exceptional lines and the list. -/
def levelPrices : List Level → List Price
  | [] => []
  | lv :: rest =>
    let (c,r,k,a,t,_) := lv
    let next := (rest.head?.map listAt).getD 0
    [⟨foldPrice lv,0,k⟩, ⟨queryPrice (2^(c+r)) a t next,17,1⟩] ++
      (if rest.isEmpty then [⟨2,0,c⟩] else [⟨pairs next * c,0,1⟩]) ++ levelPrices rest

/-- Audit the integer rounding used for the interactive ledger on the checked ladder. -/
def roundedPrices (ls : List Level) : Bool :=
  (levelPrices ls).all fun r => decide (r.numerator ≤ 2^(min r.work 64 + 64))

/-- The verifier and the certificate checker read the same levels. In addition to
    the upstream price checks, require the rate progression and stop at the first
    residual of at most five variables. -/
def geometry (first : Bool) (mu rate : Nat) : List Level → Bool
  | [] => false
  | v :: rest =>
    let (k,r,f,a,t,_) := v
    let c := levelCert v
    decide (f = (if first then 6 else 4) ∧ mu = k + f ∧ rate = r ∧
      1 ≤ r ∧ k + r ≤ 64 ∧ 1 ≤ k ∧ 1 ≤ t ∧ t < 256 ∧ t ≤ c.n ∧
      a = c.thrHi ∧ c.D < c.thrLo ∧ c.thrLo ≤ a ∧ a ≤ c.n ∧
      1 ≤ listAt v ∧ listAt v ≤ 4096 ∧ pairs (listAt v) * mu ≤ 2^64) &&
    roundedPrices (v::rest) &&
    (if k ≤ 5 then rest.isEmpty else geometry false k (r+3) rest)

def check (first : Bool) (mu rate : Nat) (ls : List Level) : Bool :=
  geometry first mu rate ls && chainChecks mu (ls.map levelCert) (ls.map levelConfig)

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
