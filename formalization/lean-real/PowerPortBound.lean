import PowerWires
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders IntegralPlain
open WordRAM.Flat.Registers Cascade.Compile
variable {n q C d t L u v D N : ℕ} {ρ : ℝ}

theorem Entry.post_bound (E : Entry n) (h : E.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v) :
    E.wireFee h hn hc p arrays ≤ postLimit D N := by
  let g := E.build h hn hc hk lo hi p
  have bill := numbered_limit g arrays deg room hu hv lo hi hn p.many
    (E.visits_up h hn hc hk lo hi p arrays)
  dsimp only [g,Entry.build] at bill
  exact bill (E.wired h hn hc p arrays)

theorem Book.post_bound (b : Book n) (h : b.Valid C L ρ) (large : Φ n ≤ q)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v) :
    b.wireFee h large arrays ≤ postLimit D N := by
  let i := select h.large q large
  exact (b.row i).post_bound (h.rows i) h.large h.time h.reserve h.lo h.hi
    (parameters h.large large) deg room hu hv arrays

end ThinMatmul.BudgetTransfer.Flat
