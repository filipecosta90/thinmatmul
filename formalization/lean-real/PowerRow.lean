import PowerPath
import PowerGuard
import StraightTotalCost

namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra StoppedList
open Cascade.Compile.Guarded (contract)
variable {n q d C t k I x y L N D m : ℕ} {ρ : ℝ}

theorem guarded_power (p : WideList.Parameters n (Φ n) q t d) (room : 2^(n*q) ≤ N) :
    2^q ≤ N ∧ t ≤ N ∧ n ≤ N := by
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_left q p.positive.1)).trans room
  have small := Nat.lt_two_pow_self.le.trans a
  have log := p.shapes.2.2.2.2.1
  have l := Nat.mul_le_mul_left t p.pos
  exact ⟨a,by omega,p.large.trans (p.many.trans small)⟩

theorem Entry.base_power (e : Entry n) (h : e.Valid d C L ρ) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d) (deg : Degree n L (catalogCost L C) (D*n))
    (room : 2^(n*q) ≤ N) : e.I^t ≤ N^D ∧ e.x^t ≤ N^D ∧ e.y^t ≤ N^D := by
  let g := e.build h hn hc hk lo hi p
  obtain ⟨i,x,y,_⟩ := g.dimensions deg lo hi (N:=2^q) le_rfl
  exact ⟨contract room i,contract room x,contract room y⟩

theorem Data.ranks (a : Data I x y k m) (v : a.Valid n d C)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (small : 2^q ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    a.r^t ≤ N^(D+(D+D)+(3*C+2)) := by
  have hp := (vector_cost (a:=0) (b:=0) p s v.size v.work
    (Nat.zero_le _) (Nat.zero_le _)).1
  let c := 3*C+2
  have vf : factor (c:ℝ) q = ↑((2^q)^c:ℕ) := by
    rw [factor,mul_comm,← Nat.cast_mul,Real.rpow_natCast,pow_mul]
    norm_cast
  have step : a.r^t ≤ I^t*(x^t*y^t) * (2^q)^c := by
    rw [show 3*C+2=c from rfl,vf] at hp
    unfold area at hp
    exact_mod_cast hp
  rw [pow_add,pow_add (N) D (D+D),pow_add N D D]
  exact step.trans (Nat.mul_le_mul (Nat.mul_le_mul sizes.1 (Nat.mul_le_mul sizes.2.1 sizes.2.2))
    (Nat.pow_le_pow_left small c))

end ThinMatmul.BudgetTransfer.Flat
