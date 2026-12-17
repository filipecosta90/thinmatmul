import StraightDepth

namespace ThinMatmul.Aspect.Scale
open ShortListScale (Φ scale scale_one)
open Population (ell r mesh_size)
open BlockVariance (sigma)

theorem Data.cap {n d : ℕ} {C x : ℝ} (h : Data C x n d) (hn : 513 ≤ n) (hc : 1 ≤ C) :
    d ≤ n^5 := by
  have ne : ell (n+1) ≤ n+1 := by
    unfold ell
    rw [Nat.add_sub_cancel]
    have lt := (Nat.log2_self_le (by omega : n ≠ 0)).trans_lt Nat.lt_two_pow_self
    by_contra! h
    exact lt.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have high : 4*(n+1)*Φ (n+1) ≤ n^5 := by
    rw [Φ,sigma]
    have le := (mesh_size (n:=n+1) (by omega)).2.1
    have a : n+1 ≤ 2*n := by omega
    calc
      _ ≤ 4*(2*n)*(2*n*(2*n*(2*n))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 a)
          (Nat.mul_le_mul a (Nat.mul_le_mul (le.trans a) (ne.trans a)))
      _ = 64*n^4 := by ring
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have xx : x ≤ ((n^5:ℕ):ℝ) := by
    apply le_trans (le_of_not_ge h.choice.next)
    exact_mod_cast high
  rw [h.exactDepth,depth]
  refine Nat.ceil_le.mpr (le_trans (div_le_self (by linarith [h.choice.two]) ?_) xx)
  have u : 1 ≤ C*scale n := one_le_mul_of_one_le_of_one_le hc (scale_one hn)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end ThinMatmul.Aspect.Scale
