import ThinMatmul.BatchRestrictionCells
import ThinMatmul.InterpolateChildren
namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.Interpolate ThinMatmul.Panel
universe u
variable {K : Type u} [Field K] {p a b c r n : Nat} {I : Type}

def inputMap (a b c r : Nat) (l : Fin 4) (x : Local p) (i : Cell p (b+r)) : K :=
  BinarySplit.inputMap a b c r (BinarySplit.Refinement.collapse l) (BinarySplit.Refinement.embed l x) i

def outputMap (a b c r : Nat) (j : Fin 4) (y : Local p) (i : Cell p (b+r+a)) : K :=
  BinarySplit.Refinement.readout r (b+a) c j y (impulse i)

theorem factor_slice (size : (p+1)*r = b+c+a) (t : Fin (a+1)) (x y : Local p)
    (l j : Fin 4) (hx : x.2 < sourceLength a b c l) :
    total (cells p (b+r)).entries (fun i =>
      total (cells p (b+r+a)).entries (fun o =>
        coefficient t i o * (inputMap a b c r l x i * outputMap a b c r j y o))) =
      BinarySplit.Refinement.matrix (K := K) a b c r t.val x y l j := by
  have ok : (BinarySplit.Refinement.embed l x).2 <
      sourceLength a b c (BinarySplit.Refinement.collapse l) := by
    rw [BinarySplit.Refinement.from_length]
    exact hx
  rw [BinarySplit.Refinement.matrix,
    ← shifted_sum t _ (BinarySplit.fits_source size _ _ ok),
    BinarySplit.Refinement.readout_sum]
  apply total_congr
  intro i _
  rw [BinarySplit.Refinement.readout_scale]
  refine Eq.trans ?_ (select _ (cells_nd p (b+r+a)) (shifted t i) (Schedule.covers _ _)
    (fun o => inputMap a b c r l x i * outputMap a b c r j y o))
  apply total_congr
  intro o _
  unfold coefficient
  split <;> simp [Semiring.one_mul,Semiring.zero_mul]

end ThinMatmul.BatchRestriction
