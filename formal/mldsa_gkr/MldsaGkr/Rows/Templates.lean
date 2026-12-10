import MldsaGkr.Rows.Words

namespace MldsaGkr.Rows

/-- Appendix A allocated 141 of 265 AND calls. -/
def Rounding {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col : Nat → B) : Circuit B := (Gates.rd col).allocate 0x1f79ffbff7ff001f8007ffc007f00007fc0007fe0007ff0000000007ffffefffffe

/-- Appendix A allocated 100 of 107 AND calls. -/
def Response {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col : Nat → B) : Circuit B := (Gates.zd col).allocate 0x7fff9ffff7ffffefffffefffffc

/-- Appendix A allocated 33 of 34 AND calls. -/
def MatrixAccept {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col : Nat → B) : Circuit B := (Gates.xa col).allocate 0x3fffffffe

/-- Appendix A allocated 27 of 28 AND calls. -/
def SampleChallenge {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col : Nat → B) : Circuit B := (Gates.sc col).allocate 0xffffffe

/-- Appendix A allocated 11 of 11 AND calls. -/
def SparseBall {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col pub : Nat → B) : Circuit B := (Gates.sb col pub).allocate 0x7ff

/-- Appendix A allocated 65 of 65 AND calls. -/
def HintDecode {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col pub : Nat → B) : Circuit B := (Gates.hd col pub).allocate 0x1ffffffffffffffff

/-- Appendix A allocated 31 of 32 AND calls. -/
def HintEnds {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]
    (col : Nat → B) : Circuit B := (Gates.he col).allocate 0xfeffffff

end MldsaGkr.Rows
