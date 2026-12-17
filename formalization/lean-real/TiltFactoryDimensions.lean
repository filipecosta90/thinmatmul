import TiltFactoryBase
import PowerRow
import TiltAreaBits

/-! The exponent in the size guard can be chosen once for all
admissible shapes and all tilts. -/
set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 850000

namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SingleRun RunLoans
open Cascade.Compile.Guarded (contract)
variable {n q d L M C D t N : ℕ} {ρ : ℝ}

theorem Tilt.dimensions {a : Three n d M} (est : DimensionsAt ρ L a)
    (hm : M^2 ≤ n) (hn : 513 ≤ n) (hl : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d) (deg : Degree n L (catalogCost L C) (D*n))
    (room : 2^(n*q) ≤ N) :
    (actualCopies L a)^t ≤ N^D ∧ ∀ i, (final L a i)^t ≤ N^D := by
  have cost : 6*L+4 ≤ catalogCost L C := le_max_left _ _
  have cp := tilt_copies hm hn hl p a
  refine ⟨contract room (power_limit (q:=q) (pow_pos cp.1 _) ?_ le_rfl),?_⟩
  · rw [Nat.cast_pow]
    have le : 2*(L:ℝ) ≤ catalogCost L C := by linarith [Nat.cast_nonneg (α:=ℝ) L]
    linarith only [(abs_le.mp cp.2.2).2,mul_le_mul_of_nonneg_right deg.copies
      (Nat.cast_nonneg (α:=ℝ) q),mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) q)]
  · intro i
    refine contract room (power_limit (q:=q) (pow_pos (est.pos i) _) ?_ le_rfl)
    have rate := (tilt_unit lo hi hm hn i).2
    have step := est.power lo hi hm hn p i
    have r := mul_le_mul_of_nonneg_right rate (show 0 ≤ (n:ℝ)*q by positivity)
    linarith only [r,(abs_le.mp step).2,mul_le_mul_of_nonneg_right deg.sides
      (Nat.cast_nonneg (α:=ℝ) q),mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) q)]

theorem Entry.wide_power (e : Entry n) (h : e.WideValid d C L M ρ)
    (hm : M^2 ≤ n) (hn : 513 ≤ n) (hl : 10504 ≤ L) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (p : WideList.Parameters n (Φ n) q t d) (deg : Degree n L (catalogCost L C) (D*n))
    (room : 2^(n*q) ≤ N) :
    e.I^t ≤ N^D ∧ e.x^t ≤ N^D ∧ e.y^t ≤ N^D ∧ e.k^t ≤ N^D := by
  obtain ⟨a,est,count,x,y,k,_⟩ := h.origin
  obtain ⟨copies,sides⟩ := Tilt.dimensions est hm hn hl lo hi p deg room
  rw [count,x,y,k]
  exact ⟨copies,sides 1,sides 2,sides 0⟩

theorem Tilt.bits (hm : M^2 ≤ n) (hn : 0 < n) (hd : Φ n ≤ d) :
    tiltBits n d M+2*Φ n ≤ 20040*d := by
  have m := (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hm
  have term : 2*d*(M^2+18*M) ≤ 38*d*n := by
    exact (Nat.mul_le_mul_left _ (show M^2+18*M ≤ 19*n by omega)).trans_eq (by ring)
  have ceil : (2*d*(M^2+18*M)+n-1)/n ≤ 38*d := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr ?_)
    rw [Nat.succ_mul (38*d) n]
    omega
  unfold tiltBits
  omega

theorem Tilt.pad_power {A : ℕ} (grow : (A:ℝ) ≤ widePad n d M)
    (hm : M^2 ≤ n) (hn : 513 ≤ n) (hc : 40080 ≤ C)
    (p : WideList.Parameters n (Φ n) q t d) (small : 2^q ≤ N) :
    A^t ≤ N^C := by
  have ap : A ≤ 2^(tiltBits n d M+2*Φ n) := by
    unfold widePad at grow
    exact_mod_cast grow
  have many := (tilt_depth hn p).2.1
  refine (Nat.pow_le_pow_left ap t).trans (le_trans ?_ (Nat.pow_le_pow_left small _))
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 20040*d*t := Nat.mul_le_mul_right t (bits hm p.positive.1 p.shapes.1)
    _ ≤ 20040*(2*q) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ many
    _ = q*40080 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end ThinMatmul.BudgetTransfer.Flat
