import ThinMatmul.BatchRestrictionPower
import ThinMatmul.BatchRestrictionSums

/-!
# A trilinear restriction for an entire batch

Each entry of each linear map is specified independently. A reader
coefficient is the product of an interpolation coefficient (with its
own square-test mask) and the coefficients of its own change of basis.
The held coefficients only select a permutation of the factors and
apply evaluation with the held mask.
-/

namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.DisjointRecovery
open ThinMatmul.PackedDigit ThinMatmul.MultiTensor
universe u
variable {K : Type u} [Field K] {p a b c r n d s m I V : Nat} {w : Labels s}

variable (S : Selection w d m)

theorem scaled (size : (p+1)*r = b+c+a) (t : Digits s (a+1)) (X Y : Fin s → Local p)
    (hx : Shape w (sourceLength a b c) X) (x h k : Digits d m) (L M N : K) :
    total (indices (Schedule.fin (a+1)) s) (fun i =>
      total (indices (cells p (b+r)) s) (fun j =>
        total (indices (cells p (b+r+a)) s) (fun l =>
          base i j l * ((if leftWord S x t = i then L else 0) *
            (M * rightWord S a b c r h X j) * (N * outWord S a b c r k Y l))))) =
      L*M*N * S.parent b c r t X Y x h k := by
  rw [← word_slice S size t X Y hx x h k]
  let ys := indices (cells p (b+r)) s
  let zs := indices (cells p (b+r+a)) s
  let f := fun i => L*M*N * total ys (fun j => total zs (fun l =>
    base i j l * (rightWord S a b c r h X j * outWord S a b c r k Y l)))
  refine Eq.trans ?_ (select _ (indices_nodup (Schedule.fin (a+1)) (List.nodup_finRange _) s)
    (leftWord S x t) (indices_cover ..) f)
  apply total_congr
  intro i _
  by_cases e : leftWord S x t = i
  · simp only [e,ite_true]
    unfold f
    rw [← pull]
    apply total_congr
    intro j _
    rw [← pull]
    apply total_congr
    intro l _
    grind
  · simp [e,Semiring.zero_mul,Semiring.mul_zero,total_zero]

def heldMap (q : Fin (m+n-1) → K)
    (x : ChildX s a I d m n) (i : RawX s a I d m n) :=
  if leftWord S x.1.2 x.2 = i.2 then
    (if x.1.1 = i.1.1 then held q i.1.2 x.1.2 else 0) else 0

def firstMap (a b c r : Nat) (q : Fin (m+n-1) → K)
    (y : ChildY s p I V d m n) (j : RawY s p (b+r) I V d m n) :=
  (if y.1.1 = j.1.1 ∧ y.2.1.1 = j.2.1 then first q j.1.2 y.1.2 y.2.1.2.1 else 0) *
  rightWord S a b c r y.1.2 (attach y.2.1.2.2 y.2.2) j.2.2

def secondMap (a b c r : Nat) (q : Fin (m+n-1) → K)
    (z : ChildY s p I V d m n) (k : RawY s p (b+r+a) I V d m n) :=
  (if z.1.1 = k.1.1 ∧ z.2.1.1 = k.2.1 then second q k.1.2 z.1.2 z.2.1.2.1 else 0) *
  outWord S a b c r z.1.2 (attach z.2.1.2.2 z.2.2) k.2.2

def maps (a b c r I V : Nat) (hp : 0 < p) (q : Fin (m+n-1) → K) :
    Maps (original K s p a b r I V d m n) (result K a b c I V d m n hp w) :=
  ⟨heldMap S q,firstMap S a b c r q,secondMap S a b c r q⟩

theorem form_eq (size : (p+1)*r = b+c+a) (q : Fin (m+n-1) → K)
    (x : ChildX s a I d m n) (y z : ChildY s p I V d m n)
    (hx : Shape w (sourceLength a b c) (attach y.2.1.2.2 y.2.2)) :
    (original K s p a b r I V d m n).form (heldMap S q x)
      (firstMap S a b c r q y) (secondMap S a b c r q z) =
    S.run b c r q x.2 y.2.2 z.2.2 x.1 y.1 z.1 y.2.1 z.2.1 := by
  refine Eq.trans (both (groups I d m n) (List.finRange (dotCount V p s))
    (indices (Schedule.fin (a+1)) s) (indices (cells p (b+r)) s)
    (indices (cells p (b+r+a)) s) (groups_nd ..) (List.nodup_finRange _) base
    (heldMap S q x) (firstMap S a b c r q y) (secondMap S a b c r q z)) ?_
  rw [groups,total_cross]
  apply total_congr
  intro g _
  rw [exchange]
  apply total_congr
  intro i _
  apply total_congr
  intro e _
  exact scaled S size x.2 (attach y.2.1.2.2 y.2.2) (attach z.2.1.2.2 z.2.2)
    hx x.1.2 y.1.2 z.1.2 (if x.1.1 = g then held q e x.1.2 else 0)
    (if y.1.1 = g ∧ y.2.1.1 = i then first q e y.1.2 y.2.1.2.1 else 0)
    (if z.1.1 = g ∧ z.2.1.1 = i then second q e z.1.2 z.2.1.2.1 else 0)

theorem valid (I V : Nat) (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q) :
    (maps S a b c r I V hp q).Valid := by
  intro x _ y hy z hz
  change ChildX s a I d m n at x
  change ChildY s p I V d m n at y z
  have ey := mem_cross.mp (mem_cross.mp (show y ∈ childY I V d m n hp w
    (sourceLength a b c) from hy)).2
  have ez := mem_cross.mp (mem_cross.mp (show z ∈ childY I V d m n hp w
    (targetLength a b c) from hz)).2
  have fy := (axes_mem _ _).mp ey.2
  have fz := (axes_mem _ _).mp ez.2
  have dot := (mem_cross.mp (mem_cross.mp ey.1).2).2
  exact (form_eq S size q x y z (attach_shape hp _ _ _ dot _ fy)).trans
    (S.run_correct hp size q distinct _ _ _ fy fz _ _ _ _ _ ey.1 ez.1)

theorem restrict (I V : Nat) (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels s) (room : m^d ≤ (typeWords w).length) :
    ∃ f : Maps (original K s p a b r I V d m n) (result K a b c I V d m n hp w),
      f.Valid := by
  obtain ⟨S⟩ := Interpolate.select w room
  exact ⟨maps S _ _ _ _ _ _ hp q,valid S I V hp size q distinct⟩

end ThinMatmul.BatchRestriction
