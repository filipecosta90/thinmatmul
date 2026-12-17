import TiltEngine
import TiltBoundaryLog

/-! Convert the integer search directly to the boundary error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open Topology SharpBoundary
variable {j : ℕ} {Δ e : ℝ} {g : Engine t L}

def Priced (g : Engine t L) (ρ A D : ℝ) (j : ℕ) :=
  ∀ (x : ℝ) (n M : ℕ), j ≤ n → M^2 ≤ n → 3*(n:ℝ)^2*Φ n ≤ x →
    let q := quotient L D n x
    ∀ K : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x+2*κ ρ*M*q-A*x/n) →
      ((g.build (rows ρ x) (cols ρ x) K).P.work:ℝ) ≤
        (2:ℝ)^(2*x+2*(M:ℝ)^2*q/n+A*((Φ n:ℝ)+M*q/(n:ℝ)))

theorem Engine.Ready.priced (h : g.Ready C D) (cp : 1 ≤ C) (ac : slack L+42 ≤ C)
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) : Priced g ρ (1+3*C) D (max 513 g.start) := by
  intro x n M hn hm hx q K width
  obtain ⟨big,valid⟩ := max_le_iff.mp hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have cap : 3*(n:ℝ)*Φ n ≤ x := le_trans (mul_le_mul_of_nonneg_right
    (by nlinarith : 3*(n:ℝ) ≤ 3*(n:ℝ)^2) (Nat.cast_nonneg _)) hx
  obtain ⟨_,upper,apply⟩ := h n valid ρ x lo hi cap
  have fit : (K:ℝ) ≤ (2:ℝ)^(κ ρ*x+2*κ ρ*M*q-(1+3*C)*q) := by
    refine width.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [mul_div_assoc (1+3*C) x]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left upper (by linarith)) _
  refine (apply M hm K fit).trans ?_
  change (2:ℝ)^(2*x)*(2:ℝ)^(2*(M:ℝ)^2*q/n+(slack L+42)*((Φ n:ℝ)+M*q/(n:ℝ))) ≤ _
  rw [← rpow_add (by norm_num : (0:ℝ)<2),← add_assoc]
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _)

def Achieved (g : Engine t L) (ρ x Δ e : ℝ) :=
  ((g.build (rows ρ x) (cols ρ x) (side (κ ρ+Δ) x)).P.work:ℝ) ≤ (2:ℝ)^((2+e)*x)

theorem Priced.crop {e : ℝ} (f : Priced g ρ A D j) (hn : j ≤ n)
    (hm : (M:ℝ)^2 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (size : (side (κ ρ+Δ) x:ℝ) ≤ (2:ℝ)^(κ ρ*x+2*κ ρ*M*(quotient L D n x)-A*x/n))
    (work :
      let q := quotient L D n x
      (2:ℝ)^(2*x+2*(M:ℝ)^2*q/n+A*((Φ n:ℝ)+M*q/(n:ℝ))) ≤ (2:ℝ)^((2+e)*x)) :
    Achieved g ρ x Δ e := by
  exact (f x n M hn (by exact_mod_cast hm) hx _ size).trans work

theorem Priced.round {e : ℝ} (f : Priced g ρ A D j) (hn : j ≤ n)
    (hn' : 513 ≤ n) (hm : (M:ℝ)^2 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (hk : 0 < κ ρ) (hd : 0 ≤ Δ)
    (size : (κ ρ+Δ)*x+x/n ≤ κ ρ*x+2*κ ρ*M*(quotient L D n x)-A*x/n)
    (work :
      let q := quotient L D n x
      (2*(M:ℝ)^2*q/n+A*((Φ n:ℝ)+M*q/(n:ℝ)))/x ≤ e) :
    Achieved g ρ x Δ e := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np : (0:ℝ) < n := zero_lt_one.trans_le p
  have t : (1:ℝ) ≤ Φ n := by exact_mod_cast (phi_bounds hn').1
  have nx : (n:ℝ) ≤ x := by
    have := le_mul_of_one_le_right (show (0:ℝ) ≤ 3*(n:ℝ)^2 by positivity) t
    nlinarith only [this,hx,p]
  have xp : 0 < x := np.trans_le nx
  refine f.crop hn hm hx ?_ ?_
  · apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) size)
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (add_le_add_right ((one_le_div np).mpr nx) _))
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    unfold side
    linarith only [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
      (by positivity : 0 ≤ (κ ρ+Δ)*x),Nat.ceil_lt_add_one
        (by positivity : 0 ≤ (2:ℝ)^((κ ρ+Δ)*x))]
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [(div_le_iff₀ xp).mp work]

end ThinMatmul.Cascade.Compile.Guarded.First
