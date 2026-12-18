import MldsaGkr.Bridge.PhysicalProducts.Readers

namespace MldsaGkr.Bridge.PhysicalProducts
open Records MatrixBinding

variable {p : Nat} (g : Stack (2^p)) (cap : 2^p ≤ 2^24)

private theorem representatives (t : Table) :
    (words g t).map BitVec.toNat = ↑((List.finRange (2^p)).flatMap (fun i => rowWords g i t)) := by
  simp only [words, rowWords, Multiset.map_coe, List.map_flatMap, List.map_filterMap]

include cap

theorem matrix_product (h : words g .xa = words g .ah) : MatrixRows.ExactProduct g := by
  have eq := congrArg (Multiset.map BitVec.toNat) h
  simpa only [representatives, xa_rows g _ cap, ah_rows g _ cap,
    MatrixRows.ExactProduct, MatrixRows.batchWords] using eq

theorem ball_product (h : words g .sc = words g .sj) :
    BallChoices.ExactProduct (p := p) (wordView g) := by
  have eq := congrArg (Multiset.map BitVec.toNat) h
  change (↑((List.finRange (2^p)).flatMap (BallChoices.scLeaves (wordView g))) : Multiset Nat) =
    ↑((List.finRange (2^p)).flatMap (BallChoices.sjLeaves (wordView g)))
  simpa only [representatives, sc_rows g _ cap, sj_rows g _ cap] using eq

theorem hint_product (h : words g .hd = words g .rd) : CommittedHint.ExactProduct g := by
  have eq := congrArg (Multiset.map BitVec.toNat) h
  simpa only [representatives, hd_rows g _ cap, rd_rows g _ cap,
    CommittedHint.ExactProduct, CommittedHint.hdWords, CommittedHint.rdWords,
    HintProduct.words] using eq

end MldsaGkr.Bridge.PhysicalProducts
