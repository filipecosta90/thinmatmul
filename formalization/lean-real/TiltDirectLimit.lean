import TiltDirectPorts

/-! A single exponent covers every guarded tilt, including the overhead
from storing the extra rows before projection. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain
open private bound_floor from StraightSourceDebitSize

variable {n q t d M N D u v : ℕ}

def tiltDegree (C : ℕ) := 2 + 2*(30000+10*C)
def directDegree (D C : ℕ) := sourceDegree D C + tiltDegree C

theorem wide_multiplier (C : ℕ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (h : Φ n ≤ q) (fit : 2^q ≤ N) :
    tiltMultiplier n q M C ≤ (N:ℝ)^(tiltDegree C) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have m2 : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have m1 : (M:ℝ) ≤ n := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hm
  have b : (Φ n:ℝ) ≤ q := by exact_mod_cast h
  have e : (M:ℝ)*q/n ≤ q := (div_le_iff₀ np).mpr (by
    rw [mul_comm (q:ℝ)];gcongr)
  have f : 2*(M:ℝ)^2*q/n ≤ 2*q := (div_le_iff₀ np).mpr (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 (by norm_num : (0:ℝ) ≤ 2))
        (Nat.cast_nonneg (α:=ℝ) q))
  have hi : 2*(M:ℝ)^2*q/n + wideAllowance C*((Φ n:ℝ)+M*(q:ℝ)/n)
      ≤ ((q*tiltDegree C:ℕ):ℝ) := by
    unfold wideAllowance tiltDegree
    push_cast
    refine (add_le_add f (mul_le_mul_of_nonneg_left (add_le_add b e) (by positivity :
      (0:ℝ) ≤ 30000+10*C))).trans_eq ?_
    ring
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hi).trans ?_
  rw [Real.rpow_natCast,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left fit (tiltDegree C)

theorem wide_source_bound (I x y C : ℕ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (fit : 2^q ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    let B := wideLimits n q (I^t) (x^t) (y^t) M C
    B.extra ≤ N^(directDegree D C) ∧ B.right ≤ N^(directDegree D C) ∧
    B.decode ≤ N^(directDegree D C) ∧ B.first u v ≤ N^(directDegree D C) := by
  intro B
  have ax : area (I^t) (x^t) (y^t) ≤ (N:ℝ)^(D+(D+D)) := by
    rw [area,pow_add,pow_add]
    exact_mod_cast Nat.mul_le_mul sizes.1 (Nat.mul_le_mul sizes.2.1 sizes.2.2)
  have nv : 0 < N := (Nat.two_pow_pos _).trans_le fit
  have uu : (u:ℝ)*v ≤ (N:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul hu hv
  have vv := source_factor_bound C ((Nat.pow_le_pow_right (by decide : 0 < 2) p.many).trans fit)
  have tx := wide_multiplier C hn hm p.many fit
  have ys : B.right ≤ N^(directDegree D C) := by
    rw [directDegree,sourceDegree_eq]
    refine le_trans (bound_floor (mul_le_mul ax (source_factor_bound C fit) nonneg (by positivity)
      |>.trans_eq (pow_add _ _ _).symm)) ?_
    exact Nat.pow_le_pow_right nv (by omega)
  refine ⟨?_,ys,ys,?_⟩
  · refine le_trans (bound_floor (mul_le_mul (mul_le_mul ax vv nonneg (by positivity))
      tx (by unfold tiltMultiplier wideFactor;positivity) (by positivity)
        |>.trans_eq (by rw [← pow_add,← pow_add] : _ = (N:ℝ)^(D+(D+D)+⌈overhead C⌉₊+tiltDegree C)))) ?_
    rw [directDegree,sourceDegree_eq]
    exact Nat.pow_le_pow_right nv (by omega)
  · apply bound_floor
    refine (mul_le_mul (mul_le_mul (mul_le_mul uu ax area_pos (by positivity))
      tx (by unfold tiltMultiplier wideFactor;positivity) (by positivity)) vv nonneg (by positivity)).trans_eq ?_
    rw [directDegree,sourceDegree_eq,pow_add _ _ (tiltDegree C),
      pow_add _ (D+(D+D)+⌈overhead C⌉₊) 2,pow_add _ (D+(D+D))]
    ring

end ThinMatmul.BudgetTransfer.Flat
