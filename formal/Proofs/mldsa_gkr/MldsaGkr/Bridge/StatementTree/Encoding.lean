import Std

namespace MldsaGkr.Bridge.StatementTree

abbrev BytesN (n : Nat) := Vector UInt8 n
abbrev Wire := Array UInt8
abbrev Digest := BytesN 32
abbrev Hash := Wire → Digest

/-- The context is fixed to the empty string throughout the domain. -/
structure Record where
  pk : BytesN 1312
  msg : BytesN 32
  sigPrefix : BytesN 32
  deriving DecidableEq

def le32 (x : Nat) : BytesN 4 :=
  #v[x.toUInt8, (x / 256).toUInt8, (x / 65536).toUInt8, (x / 16777216).toUInt8]

theorem le32_inj {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) (h : le32 x = le32 y) :
    x = y := by
  have byte (i : Fin 4) := congrArg (fun v : BytesN 4 => (v[i]).toNat) h
  have h0 := byte 0
  have h1 := byte 1
  have h2 := byte 2
  have h3 := byte 3
  change x % 256 = y % 256 at h0
  change x / 256 % 256 = y / 256 % 256 at h1
  change x / 65536 % 256 = y / 65536 % 256 at h2
  change x / 16777216 % 256 = y / 16777216 % 256 at h3
  lia

def leafTag : Bool → BytesN 12
  | true => ⟨"mldsa/leaf/r".toUTF8.data, by decide⟩
  | false => ⟨"mldsa/leaf/p".toUTF8.data, by decide⟩

def leaf (real : Bool) (i : Nat) (r : Record) : Wire :=
  (leafTag real ++ le32 i ++ r.pk ++ r.msg ++ r.sigPrefix).toArray

theorem leaf_inj {a b : Bool} {i j : Nat} {r s : Record} (hi : i < 2^32) (hj : j < 2^32)
    (h : leaf a i r = leaf b j s) : a = b ∧ i = j ∧ r = s := by
  have hv : leafTag a ++ le32 i ++ r.pk ++ r.msg ++ r.sigPrefix =
      leafTag b ++ le32 j ++ s.pk ++ s.msg ++ s.sigPrefix := Vector.toArray_inj.mp h
  obtain ⟨hv, hs⟩ := Vector.append_inj hv
  obtain ⟨hv, hm⟩ := Vector.append_inj hv
  obtain ⟨hv, hk⟩ := Vector.append_inj hv
  obtain ⟨ht, hi'⟩ := Vector.append_inj hv
  refine ⟨?_, le32_inj hi hj hi', ?_⟩
  · cases a <;> cases b <;> first | rfl | exact absurd ht (by decide)
  · cases r; cases s; congr

def nodeTag : Array UInt8 := "mldsa/node/v1".toUTF8.data ++ Array.replicate 3 0

def headerTag : Array UInt8 := "mldsa/stmt/v1".toUTF8.data ++ Array.replicate 3 0

def node (left right : Digest) : Wire :=
  nodeTag ++ (left ++ right).toArray

theorem node_inj {a b c d : Digest} (h : node a b = node c d) : a = c ∧ b = d := by
  apply Vector.append_inj
  apply Vector.toArray_inj.mp
  exact (Array.append_inj h rfl).2

def header (n p : Nat) (root : Digest) : Wire :=
  headerTag ++
    (le32 n ++ le32 p ++ le32 1 ++ le32 0 ++ root).toArray

theorem header_inj {n m p q : Nat} {a b : Digest} (hn : n < 2^32) (hm : m < 2^32)
    (h : header n p a = header m q b) : n = m ∧ a = b := by
  have hv : le32 n ++ le32 p ++ le32 1 ++ le32 0 ++ a =
      le32 m ++ le32 q ++ le32 1 ++ le32 0 ++ b := by
    apply Vector.toArray_inj.mp
    exact (Array.append_inj h rfl).2
  obtain ⟨hv, hr⟩ := Vector.append_inj hv
  exact ⟨le32_inj hn hm (Vector.append_inj_left (Vector.append_inj_left (Vector.append_inj_left hv))), hr⟩

end MldsaGkr.Bridge.StatementTree
