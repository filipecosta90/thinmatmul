import ThinMatmul.PackedBranchLower

/-!
# Matrix entries of the output reader over a commutative ring

Linearity of both output blocks is enough to read out a shifted
array one parent coordinate at a time. Prove it for the ordinary
inverse and for the parallel projected inverse.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.BinarySplit
universe u
variable {K : Type u} [CommRing K] {h n m r b c u₀ : Nat} {s : Bool}

def blend (a : K) (x y : Poly K) : Poly K := fun k => x k + a*y k
def blendRows (a : K) (x y : Rows K m) : Rows K m := fun j => blend a (x j) (y j)

theorem blend_shift (a : K) (x y : Poly K) :
    shift r (blend a x y) = blend a (shift r x) (shift r y) := by
  funext k
  simp only [shift,blend]
  split <;> grind

theorem blend_combine (a : K) (x y : Rows K (m+1)) :
    combine r m (blendRows a x y) = blend a (combine r m x) (combine r m y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : tail (blendRows a x y) = blendRows a (tail x) (tail y) := rfl
    rw [combine,e,ih,blend_shift,combine,combine]
    funext i
    simp only [add_at,blend,blendRows]
    grind

theorem blend_back (a : K) (x y : Rows K m) (f g : Poly K) :
    backwards r m (blendRows a x y) (blend a f g) =
      blendRows a (backwards r m x f) (backwards r m y g) := by
  induction m with
  | zero =>
    funext i k
    have : i = 0 := by omega
    rw [this]
    rfl
  | succ m ih =>
    have e : tail (blendRows a x y) = blendRows a (tail x) (tail y) := rfl
    rw [backwards,e,ih,backwards,backwards]
    funext i k
    cases i using Fin.cases with
    | zero =>
      change (blend a (x 0) (y 0) + shift r (blend a _ _)) k = _
      rw [blend_shift]
      simp only [blendRows,blend,cons_zero,add_at]
      grind
    | succ i => rfl

theorem blend_pull (a : K) (x y : Rows K (m+1)) :
    pull r (blendRows a x y) = blendRows a (pull r x) (pull r y) := by
  have e (k : Nat) (f g : Poly K) : -drop k (blend a f g) = blend a (-drop k f) (-drop k g) := by
    funext i
    simp only [neg_at,drop,blend]
    grind
  rw [pull,blend_combine,e,blend_back]; rfl

theorem blend_read (a : K) (x y : Rows K m) :
    read r b c (blendRows a x y) = blend a (read r b c x) (read r b c y) := by
  cases m with
  | zero =>
    funext i
    simp [read,blend,Semiring.mul_zero,AddCommMonoid.zero_add]
  | succ m =>
    funext i
    simp only [read,Q,blend_combine,middle,blend]
    split <;> grind

def DLinear (D : Decoder K u₀ m r b) :=
  ∀ (a : K) x y, D.get (x + scaleAt a y) = D.get x + scaleAt a (D.get y)

theorem plain_linear (K : Type u) [CommRing K] (u₀ : Nat) (fit : b ≤ (m+1)*r) :
    DLinear (plainDecoder K u₀ fit) :=
  fun a x y => funext fun i => blend_pull a (x i) (y i)

theorem direction_linear (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n) (hh : 0 < h) :
    DLinear (directionDecoder K s hn hh) := by
  intro a x y
  exact (decode_add hn hh (s:=s) x (scaleAt a y)).trans
    (congrArg ((decode hn hh (s:=s) x) + ·) (decode_scale hn hh y a))

end ThinMatmul.PackedBranch.Parallel
