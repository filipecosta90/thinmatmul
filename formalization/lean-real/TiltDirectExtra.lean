import TiltDirectBounds

/-! Actual coefficient-vector generation at every prime on the selected
page. Its arithmetic is paid in directCost. This charge is for the
separate visits, indexing, and construction of the structure tables. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6900
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders
open Cascade.Compile (sum_bounded)
variable {n q t d C M u v D N L : ℕ} {ρ : ℝ}

theorem Entry.extra_le (e : Entry n) (h : e.WideValid d C L M ρ)
    (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (arrays : q ≤ u*v)
    (hl : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (deg : Degree n L (catalogCost L C) (D*n)) (guard : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (ready : ∀ i, Writing.Ready (e.cell i).2 (viewBase C D N)) :
    ((indices n).map fun i =>
      ((e.cell i).2.vectors t u v).extra (h.data i).hm).sum ≤ directExtraLimit C D N := by
  have count : (indices n).length ≤ N^3000 := by
    have len : (indices n).length = (choices n).card := by simp [indices]
    exact len.le.trans (common_limit (C:=C) hn p.many (guarded_power p guard).1).1
  obtain ⟨ii,xx,yy,_⟩ := e.wide_power h hm hn hl lo hi p deg guard
  have copies := e.seven_copies h hm hn hl p
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right (extraCap C D N) count)
  exact fun i _ => (e.cell i).2.extra_le hn hm pos p h.fits (h.data i) arrays copies
    guard hu hv ⟨ii,xx,yy⟩ (ready i) (e.direct_modulus_le h hn hm p i)

namespace Tilt.Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) (M : ℕ)
    (hm : M^2 ≤ n)

def directExtraCost (_hp : 1 ≤ M) (q : ℕ) (hq : Φ n ≤ q) (u v : ℕ) (_room : q ≤ u*v) :=
  let p := parameters h.large hq
  let e := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  ((indices n).map fun i =>
    ((e.val.cell i).2.vectors (copies n q) u v).extra (e.property.data i).hm).sum

theorem directExtraCost_le (hp : 1 ≤ M) (q : ℕ) (hq : Φ n ≤ q)
    (u v : ℕ) (room : q ≤ u*v) (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (guard : 2^(n*q) ≤ 8*N) (hu : u ≤ 8*N) (hv : v ≤ 8*N) :
    h.directExtraCost hl j M hm hp q hq u v room ≤ directExtraLimit (scaleCost L) D (8*N) := by
  let p := parameters h.large hq
  let e := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  have lo : 0 ≤ Grid.point n j.val := by unfold Grid.point;positivity
  have hi : Grid.point n j.val ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)) (by positivity)
  exact e.val.extra_le e.property h.large hm hp p room (by omega) lo hi
    deg guard hu hv (h.entry_ready hl j M hm _ p.shapes.1 p.shapes.2.1 p deg guard)

end Tilt.Paid
end ThinMatmul.BudgetTransfer.Flat
