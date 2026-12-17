import CascadeTarget
import BoundaryUniform

/-! A widened list yields a signed circuit on the exact requested
rectangle. The one bit of slack pays for rounding the target width. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real Filter Topology ShortListScale BudgetTransfer
open SharpBoundary (quotient)
noncomputable section

variable {ρ x A D δ Δ : ℝ} {n L M j : ℕ}

def Wide (ρ A D : ℝ) (L j : ℕ) : Prop :=
  ∀ (x : ℝ) (n M : ℕ), j ≤ n → M^2 ≤ n → 3*(n:ℝ)^2*Φ n ≤ x →
    let q := quotient L D n x
    ∃ (k : ℕ) (P : Rect ρ x k), P.Correct ∧
      (2:ℝ)^(κ ρ*x+2*κ ρ*M*q-A*x/n) ≤ k ∧
      (P.work:ℝ) ≤ (2:ℝ)^(2*x+ (2*(M:ℝ)^2*q/n+A*((Φ n:ℝ)+M*q/(n:ℝ))))

theorem Transfer.wide (h : Transfer δ L) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) :
    ∃ A D : ℝ, 1 ≤ A ∧ 0 ≤ D ∧ ∃ j : ℕ, Wide ρ A D L j := by
  obtain ⟨A,D,ha,hd,N,f⟩ := h
  refine ⟨A,D,ha,hd,max 513 N,?_⟩
  intro x n M hj hm hx
  obtain ⟨hn,hN⟩ := max_le_iff.mp hj
  have big : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have cap : 3*(n:ℝ)*Φ n ≤ x :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 3*(n:ℝ) ≤ 3*(n:ℝ)^2)
      (Nat.cast_nonneg _)) hx
  obtain ⟨_,_,upper,build⟩ := f n hN ρ x lo hi cap
  obtain ⟨k,pos,P,ok,cost,width⟩ := build M hm
  refine ⟨k,P,ok,?_,?_⟩
  · apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity : (0:ℝ) < k)).mp
    rw [mul_div_assoc A x]; exact (sub_le_sub_left (mul_le_mul_of_nonneg_left upper (zero_le_one.trans ha)) _).trans width
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2) (2*x)]
    exact cost.work

def Achieves (ρ x Δ e : ℝ) : Prop :=
  ∃ P : Rect ρ x (side (κ ρ+Δ) x), P.Correct ∧ (P.work:ℝ) ≤ (2:ℝ)^((2+e)*x)

theorem Wide.crop {e : ℝ} (f : Wide ρ A D L j) (hn : j ≤ n)
    (hm : (M:ℝ)^2 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (size : (side (κ ρ+Δ) x:ℝ) ≤ (2:ℝ)^(κ ρ*x+2*κ ρ*M*(quotient L D n x)-A*x/n))
    (work :
      let q := quotient L D n x
      (2:ℝ)^(2*x+2*(M:ℝ)^2*q/n+A*((Φ n:ℝ)+M*q/(n:ℝ))) ≤ (2:ℝ)^((2+e)*x)) :
    Achieves ρ x Δ e := by
  obtain ⟨k,P,ok,width,w⟩ := f x n M hn (by exact_mod_cast hm) hx
  have fit := (Nat.cast_le (α:=ℝ)).mp (size.trans width)
  obtain ⟨Q,h,_,p⟩ := Straight.Bilinear.crop ok le_rfl le_rfl fit
  refine ⟨Q,h,((Nat.cast_le (α:=ℝ)).mpr p).trans (w.trans ?_)⟩
  rw [← add_assoc]
  exact work

theorem Wide.round {e : ℝ} (f : Wide ρ A D L j) (hn : j ≤ n)
    (hn' : 513 ≤ n) (hm : (M:ℝ)^2 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (hk : 0 < κ ρ) (hd : 0 ≤ Δ)
    (size : (κ ρ+Δ)*x+x/n ≤ κ ρ*x+2*κ ρ*M*(quotient L D n x)-A*x/n)
    (work :
      let q := quotient L D n x
      (2*(M:ℝ)^2*q/n+A*((Φ n:ℝ)+M*q/(n:ℝ)))/x ≤ e) :
    Achieves ρ x Δ e := by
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

end
end ThinMatmul.Cascade
