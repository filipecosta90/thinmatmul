import ThinMatmul.MultiRules
import ThinMatmul.PackedHistoryRank

/-!
Reader separation at one node of a history. The three continuations
may have unrelated coordinate sets. Vanishing on the scheduled
coordinates survives arbitrary further linear maps on the three legs.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor ScanCircuit
universe u
variable {K : Type u} [CommRing K] {w : PackedHistory.Batch}
  {T U C : Tensor K} {D E : PackedHistory.Rank w → Tensor K}

structure Siblings {w : PackedHistory.Batch} (T : Tensor K)
    (D : PackedHistory.Rank w → Tensor K) where
  step : ∀ i, Restriction T (D i)
  zero : ∀ i j k, j ≠ k → ∀ x ∈ (D i).xs, ∀ y ∈ (D j).ys, ∀ z ∈ (D k).zs,
    T.form ((step i).maps.left x) ((step j).maps.right y) ((step k).maps.out z) = 0

theorem vanish {I : Type} (s : List I) (f : I → K) (h : ∀ i ∈ s, f i = 0) : sumOn s f = 0 :=
  (congr_sum s h).trans (sumOn_zero s)

theorem continued {A B C A' B' C' : Tensor K} (a : Restriction T A) (b : Restriction T B)
    (c : Restriction T C) (f : Restriction A A') (g : Restriction B B') (r : Restriction C C')
    (zero : ∀ x ∈ A.xs, ∀ y ∈ B.ys, ∀ z ∈ C.zs,
      T.form (a.maps.left x) (b.maps.right y) (c.maps.out z) = 0)
    (x : A'.X) (y : B'.Y) (z : C'.Z) :
    T.form ((a.thenDo f).maps.left x) ((b.thenDo g).maps.right y)
      ((c.thenDo r).maps.out z) = 0 := by
  unfold Restriction.thenDo Maps.comp
  dsimp only
  rw [Tensor.left_sum]
  apply vanish
  intro i hi
  rw [Tensor.right_sum, mul_sum]
  apply vanish
  intro j hj
  rw [Tensor.out_sum, mul_sum, mul_sum]
  apply vanish
  intro k hk
  rw [zero _ hi _ hj _ hk, Semiring.mul_zero, Semiring.mul_zero, Semiring.mul_zero]

namespace Siblings

def prepend (s : Siblings T D) (f : Restriction U T) : Siblings U D where
  step i := f.thenDo (s.step i)
  zero i j k ne x hx y hy z hz :=
    (Maps.apply f.valid _ _ _).trans (s.zero i j k ne x hx y hy z hz)

def post (s : Siblings T D) (g : ∀ i, Restriction (D i) (E i)) : Siblings T E where
  step i := (s.step i).thenDo (g i)
  zero i j k ne x _ y _ z _ := continued _ _ _ _ _ _ (s.zero i j k ne) x y z

def keep [DecidableEq C.X] [DecidableEq C.Y] [DecidableEq C.Z] (s : Siblings T D)
    (nd : C.Distinct) : Siblings (T.prod C) (fun i => (D i).prod C) where
  step i := (s.step i).keep nd
  zero i j k ne x hx y hy z hz := by
    exact (Tensor.form_prod T C ((s.step i).maps.left x.1) ((s.step j).maps.right y.1)
      ((s.step k).maps.out z.1) ((Restriction.pass nd).maps.left x.2)
      ((Restriction.pass nd).maps.right y.2) ((Restriction.pass nd).maps.out z.2)).trans
      (by rw [s.zero i j k ne _ (member hx).1 _ (member hy).1 _ (member hz).1,
        Semiring.zero_mul])

end Siblings
end ThinMatmul.PackedRestriction
