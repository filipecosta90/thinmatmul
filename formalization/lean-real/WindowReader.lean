import WindowDense
import WindowShort
import ThinMatmul.PackedBranchWired

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 600000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch.Parallel ReaderSwap MultiTensor
open PackedBranch (Job)
open VectorBranch.Routed (Old New)
attribute [local instance high] wired
variable {m : ℕ} {hm : 0 < m} {j : Job}

def lenY (j : Job) (q : Bool) := if q then j.c+j.a else j.b
def lenZ (j : Job) (q : Bool) := if q then j.c else j.b+j.a

abbrev SrcY (f : Method (K hm) j) (w : ℕ) := New f.second f.n w (lenY j)
abbrev SrcZ (f : Method (K hm) j) (w : ℕ) := New f.second f.n w (lenZ j)
abbrev DstY (f : Method (K hm) j) (w : ℕ) := Old f.second f.n w (j.b+j.r)
abbrev DstZ (f : Method (K hm) j) (w : ℕ) := Old f.second f.n w (j.b+j.r+j.a)

def right (f : Method (K hm) j) (w : ℕ) (y : SrcY f w) (x : DstY f w) : K hm :=
  let ready := ready_rounded f.second f.n w
  let key := posted ready y.1 y.2
  short f.pos ready (round_loss f.pos _ _).1 (fun i => classInput f.pos (delta i))
    (value (f.split.put y.1 key.1)) key.2 x.1 x.2

def out (f : Method (K hm) j) (w : ℕ) (y : SrcZ f w) (x : DstZ f w) : K hm :=
  let ready := ready_rounded f.second f.n w
  let key := posted ready y.1 y.2
  short f.pos ready (round_loss f.pos _ _).1 (fun i => classOutput f.pos (delta i))
    (fun t => f.split.get y.1 key.1 (PackedBranch.Parallel.unit t)) key.2 x.1 x.2

theorem right_eq (f : Method (K hm) j) (w : ℕ) (y : SrcY f w) (x : DstY f w) :
    right f w y x = ((f.split.routed f.pos w).step y.1).maps.right y.2 x :=
  (short_eq ..).trans (f.split.wired_right f.pos _ _ y.1 y.2 x.1 x.2).symm

theorem out_eq (f : Method (K hm) j) (w : ℕ) (y : SrcZ f w) (x : DstZ f w) :
    out f w y x = ((f.split.routed f.pos w).step y.1).maps.out y.2 x :=
  (short_eq ..).trans (f.split.wired_out f.pos _ _ y.1 y.2 x.1 x.2).symm

end ThinMatmul.IntegralAlgebra.Recover
