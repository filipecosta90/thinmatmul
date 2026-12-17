import TiltDirectTotal

/-! The positive-tilt meter at the actual selected depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Paid
open ShortListScale
variable {n t L D N : ℕ}
    (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) (M : ℕ)
    (hm : M^2 ≤ n) (hp : 1 ≤ M) (q : ℕ) (hq : Φ n ≤ q)
    (u v : ℕ) (room : q ≤ u*v)

def directCost :=
  let p := parameters h.large hq
  let e := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  let copies := e.val.seven_copies e.property hm h.large (by omega) p
  ((IntegralPlain.indices n).map fun i => (e.val.cell i).2.direct_fee h.large hm hp p
    e.property.fits (e.property.data i) room copies).sum

theorem directCost_le (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (guard : 2^(n*q) ≤ 8*N) (hu : u ≤ 8*N) (hv : v ≤ 8*N) :
    h.directCost hl j M hm hp q hq u v room ≤ directLimit (scaleCost L) D (8*N) := by
  let p := parameters h.large hq
  let e := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  have copies := e.val.seven_copies e.property hm h.large (by omega) p
  have lo : 0 ≤ Grid.point n j.val := by unfold Grid.point;positivity
  have hi : Grid.point n j.val ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)) (by positivity)
  exact e.val.direct_bill_le e.property h.large hm hp p room copies (by omega) lo hi
    deg guard hu hv (h.entry_ready hl j M hm _ p.shapes.1 p.shapes.2.1 p deg guard)

end ThinMatmul.BudgetTransfer.Flat.Tilt.Paid
