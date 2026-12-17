import TiltDirectRecord

/-! Visit all common prime orders at a retained depth. The interval for
the tilt and all the numerical guard conditions appear only in proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6100
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders Cascade.Compile
variable {n q t d C M u v D N L : ℕ} {ρ : ℝ}

def directLimit (C D N : ℕ) := N^3000 * directCap C D N

theorem directLimit_poly (C D : ℕ) : Poly (directLimit C D) :=
  (Poly.linear.power 3000).mul (directCap_poly C D)

theorem directLimit_eight (C D : ℕ) : Poly (fun N => directLimit C D (8*N)) := by
  obtain ⟨p,h⟩ := directLimit_poly C D
  obtain ⟨r,g⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 2)).power p)
  exact ⟨r,fun N => (h (8*N)).trans (g N)⟩

namespace Entry
variable (e : Entry n) (h : e.WideValid d C L M ρ) (hn : 513 ≤ n)
  (hm : M^2 ≤ n) (pos : 1 ≤ M)
  (p : WideList.Parameters n (Φ n) q t d) (arrays : q ≤ u*v) (copies : 7 ≤ e.I)

def direct_bill :=
  ((indices n).map fun i =>
    (e.cell i).2.direct_fee hn hm pos p h.fits (h.data i) arrays copies).sum

theorem direct_bill_le (hl : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (deg : Degree n L (catalogCost L C) (D*n)) (guard : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (ready : ∀ i, Writing.Ready (e.cell i).2 (viewBase C D N)) :
    e.direct_bill h hn hm pos p arrays copies ≤ directLimit C D N := by
  have count : (indices n).length ≤ N^3000 := by
    have len : (indices n).length = (SmoothOrders.choices n).card := by simp [indices]
    exact len.le.trans (common_limit (C:=C) hn p.many (guarded_power p guard).1).1
  obtain ⟨ii,xx,yy,_⟩ := e.wide_power h hm hn hl lo hi p deg guard
  unfold direct_bill
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right (directCap C D N) count)
  exact fun i _ => (e.cell i).2.direct_fee_le hn hm pos p h.fits (h.data i) arrays copies
    (e.direct_modulus_le h hn hm p i) guard hu hv ⟨ii,xx,yy⟩ (ready i)

end Entry
end ThinMatmul.BudgetTransfer.Flat
