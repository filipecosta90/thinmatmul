import VectorRender

/-! Raw vector operand generators at a selected catalogue entry. -/
set_option cleanup.letToHave false
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders RawPort
open Cascade.Compile (Poly)
variable {m n C d q D N I x y k u v t : ℕ}

namespace Data
variable (a : Data I x y k m)
def vectorSupply (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    VectorSource (a.sourceCode hn hc p s size h) room (regBound C D N) := by
  obtain ⟨_,i,fx,fy,fk,_,_,r,_,a₁,a₂,c,w⟩ := a.reg_guard hn hc p s size h fit hu hv sizes su sv
  have ct : t ≤ regBound C D N := (Nat.le_mul_of_pos_left t (by decide : 0 < 2304)).trans c
  exact a.rawVectors hn hc p s size h room ct i fx fy fk r a₁ a₂ w

end Data
end ThinMatmul.BudgetTransfer.Flat
