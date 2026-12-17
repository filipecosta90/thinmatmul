import ThinMatmul.PackedBranchTwoMoves
import ThinMatmul.PackedRestrictionBranch

/-!
# Parallel copies on one root as a tensor restriction

The matrices retain an independent parallel index on the two
reader legs. The exchange schedule fixes its otherwise unused digit
at zero. The unrestricted mixed corner vanishes in the orientation
forced by unequal same-weight ranks.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedDigit (cross_length)
universe u
variable {K : Type u} [CommRing K] {u₀ m a b c r : Nat}

def width (m : Nat) (q : Bool) := if q then 1 else m+1
theorem width_le (m : Nat) (q : Bool) : width m q ≤ m+1 := by cases q <;> simp [width]

def side (u₀ m b : Nat) (q : Bool) : List (Address u₀ m) :=
  (cells u₀ (width m q) b).map fun x => (x.1,Fin.castLE (width_le m q) x.2.1,x.2.2.val)

theorem side_bound {q : Bool} {x : Address u₀ m} (h : x ∈ side u₀ m b q) :
    x.2.2 < b ∧ x.2.1.val < width m q := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact ⟨y.2.2.isLt,y.2.1.isLt⟩

theorem side_count (u₀ m b : Nat) (q : Bool) :
    (side u₀ m b q).length = u₀*width m q*b := by
  simp [side,cells,cross_length,Nat.mul_assoc]

def root (K : Type u) [CommRing K] (u₀ m a b r : Nat) : Tensor K where
  X := Fin (a+1)
  Y := Cell u₀ m (b+r)
  Z := Cell u₀ m (b+r+a)
  xs := List.finRange _
  ys := cells _ _ _
  zs := cells _ _ _
  coeff t x y := delta (move t x) y

def leaf (K : Type u) [CommRing K] (u₀ m a b c : Nat) (q : Bool) : Tensor K where
  X := Fin (a+1)
  Y := Address u₀ m
  Z := Address u₀ m
  xs := List.finRange _
  ys := side u₀ m (if q then c+a else b) q
  zs := side u₀ m (if q then c else b+a) q
  coeff t := child t.val q

namespace Split
variable (S : Split K u₀ m a b c r)

def maps (q : Bool) : Maps (root K u₀ m a b r) (leaf K u₀ m a b c q) where
  left t := delta (I:=Fin (a+1)) t
  right x := value (S.put q x)
  out y z := S.get q y (unit z)

theorem evaluation (t : Fin (a+1)) (i q j : Bool) (x y : Address u₀ m)
    (hx : x ∈ (leaf K u₀ m a b c q).ys) :
    (root K u₀ m a b r).form ((S.maps i).left t)
      ((S.maps q).right x) ((S.maps j).out y) = S.slice t.val q j x y := by
  let F := fun z => S.slice z q j x y
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) t (List.mem_finRange _)
    (fun w => F w.val))
  apply congr_sum
  intro w _
  change Fin (a+1) at w
  unfold F
  rw [← S.factor w q j x y (side_bound hx).1,mul_sum]
  apply congr_sum
  intro v _
  rw [mul_sum]
  apply congr_sum
  intro z _
  change delta (move w v) z *
    (delta t w * value (S.put q x) v * S.get j y (unit z)) = _
  grind

def restrict (q : Bool) : Restriction (root K u₀ m a b r) (leaf K u₀ m a b c q) where
  maps := S.maps q
  valid t _ x hx y hy := (S.evaluation t q q q x y hx).trans
    (S.diagonal (Nat.le_of_lt_succ (t : Fin (a+1)).isLt) q x y (side_bound hx).1 (side_bound hy).1)

theorem vanish (i : Bool) (t : Fin (a+1)) (x y : Address u₀ m)
    (hx : x ∈ (leaf K u₀ m a b c false).ys) :
    (root K u₀ m a b r).form ((S.restrict i).maps.left t)
      ((S.restrict false).maps.right x) ((S.restrict true).maps.out y) = 0 :=
  (S.evaluation t i false true x y hx).trans
    (S.lower (Nat.le_of_lt_succ t.isLt) x y (side_bound hx).1)

end Split
end ThinMatmul.PackedBranch.Parallel
