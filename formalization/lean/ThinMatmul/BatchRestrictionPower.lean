import ThinMatmul.BatchRestrictionTypes

/-!
# Factoring the reader sums on s convolutions

Each of the two reader maps is a product of its own one-digit basis
coefficients. The order of the factors can be different on all three
legs until the square test is applied.
-/

namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {p a b c r n d s m : Nat} {w : Labels s}

theorem double_factor {K : Type u} [CommRing K] {Y Z : Type} (ys : Schedule Y) (zs : Schedule Z)
    (f : Fin s → Y → Z → K) :
    total (indices ys s) (fun y => total (indices zs s) (fun z =>
      prod (fun i => f i (y i) (z i)))) =
    prod (fun i => total ys.entries (fun j => total zs.entries (f i j))) := by
  refine Eq.trans ?_ (factor ys (fun i j => total zs.entries (f i j)))
  apply total_congr
  intro y _
  exact factor zs (fun i t => f i (y i) t)

variable (S : Selection w d m)

def leftWord (x : Digits d m) (t : Digits s (a+1)) : Digits s (a+1) :=
  t ∘ S.order x

def rightWord (a b c r : Nat) (h : Digits d m) (X : Fin s → Local p)
    (y : Word s (Cell p (b+r))) : K :=
  prod (fun i => inputMap a b c r (S.code h i) (X (S.order h i)) (y i))

def outWord (a b c r : Nat) (k : Digits d m) (Y : Fin s → Local p)
    (z : Word s (Cell p (b+r+a))) : K :=
  prod (fun i => outputMap a b c r (S.code k i) (Y (S.order k i)) (z i))

theorem word_slice (size : (p+1)*r = b+c+a)
    (t : Digits s (a+1)) (X Y : Fin s → Local p)
    (hx : Shape w (sourceLength a b c) X) (x h k : Digits d m) :
    total (indices (cells p (b+r)) s) (fun y =>
      total (indices (cells p (b+r+a)) s) (fun z =>
        base (leftWord S x t) y z *
        (rightWord S a b c r h X y * outWord S a b c r k Y z))) =
    S.parent (K := K) b c r t X Y x h k := by
  let f := fun (i : Fin s) y z => coefficient (t (S.order x i)) y z *
    (inputMap a b c r (S.code h i) (X (S.order h i)) y *
      outputMap (K := K) a b c r (S.code k i) (Y (S.order k i)) z)
  simp only [base,rightWord,outWord,prod_mul]
  refine Eq.trans (double_factor _ _ f) ?_
  apply congrArg prod
  funext i
  apply factor_slice size
  rw [S.labels]
  exact (hx _).1

end ThinMatmul.BatchRestriction
