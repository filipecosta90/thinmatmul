import RegRender
import RegPrices

/-! Concrete numeric names and operand rendering charge at every selected entry. -/
set_option cleanup.letToHave false
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders WireNames
open Cascade.Compile (Poly)
variable {m n C d q D N I x y k u v t : ℕ}

noncomputable def namesLimit (C D N : ℕ) := costLimit (regBound C D N)

theorem namesLimit_poly (C D : ℕ) : Poly (namesLimit C D) :=
  costLimit_poly (regBound_poly C D)

namespace Data
variable (a : Data I x y k m)
def supply (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    NamedSource (a.sourceCode hn hc p s size h) room (regBound C D N) t := by
  obtain ⟨up,i,x,y,k,bu,bv,r,slot,a₁,a₂,c,w⟩ := a.reg_guard hn hc p s size h fit hu hv sizes su sv
  exact (a.rawNames hn hc p s size h room up i x y k bu bv r slot a₁ a₂ c w)

theorem rendered (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    NamedRaw.cost (a.supply hn hc p s size h room fit hu hv sizes su sv) ≤ namesLimit C D N := by
  obtain ⟨up,i,x,y,k,bu,bv,r,slot,a₁,a₂,c,w⟩ := a.reg_guard hn hc p s size h fit hu hv sizes su sv
  obtain ⟨extra,raw⟩ := a.raw_guard hn hc p s size h room fit hu hv sizes
  exact NamedRaw.cost_le _ i x y k bu bv w extra c raw

end Data
end ThinMatmul.BudgetTransfer.Flat
