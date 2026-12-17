import TiltLedger
import PowerTotal

/-! Every allowed tilt incurs a loss of at most two bits per
panel and the two linear contributions. This works on failed
as well as successful guarded trials. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer
open ShortListScale GroupedRect.Combine Straight Real
variable {n q N u v L m M : ℕ} {ρ A B : ℝ}

theorem Degree.reduce (d : Degree n L A m) (h : B ≤ A) : Degree n L B m :=
  ⟨h.trans d.size,(add_le_add_right h _).trans d.copies,(add_le_add_right h _).trans d.sides⟩

namespace Tilting
variable (g : Tilting n q M L ρ A)
theorem dimensions (deg : Degree n L A m) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (room : 2^q ≤ N) :
    g.F.I ≤ N^m ∧ g.F.x ≤ N^m ∧ g.F.y ≤ N^m ∧ g.F.k ≤ N^m := by
  have x := g.valid.fits.nonempty.trans_le (le_min_iff.mp g.valid.fits.fits).1
  have y := g.valid.fits.nonempty.trans_le (le_min_iff.mp g.valid.fits.fits).2
  have sum := mul_le_mul_of_nonneg_right deg.sides (Nat.cast_nonneg (α:=ℝ) q)
  have xl := power_limit (m:=m) x (by
    linarith only [sum,(abs_le.mp g.valid.rows).2,
      mul_nonneg lo (show 0 ≤ (n:ℝ)*q by positivity)]) room
  have yl := power_limit (m:=m) y (by
    linarith only [sum,(abs_le.mp g.valid.cols).2,
      mul_le_mul_of_nonneg_right hi (show 0 ≤ (n:ℝ)*q by positivity)]) room
  refine ⟨power_limit g.valid.fits.copies ?_ room,xl,yl,
    (le_min_iff.mp g.valid.fits.fits).1.trans xl⟩
  linarith only [(abs_le.mp g.valid.copies).2,
    mul_le_mul_of_nonneg_right deg.copies (Nat.cast_nonneg (α:=ℝ) q)]


theorem wide_le (hn : 0 < n) (hm : M^2 ≤ n) (ha : 0 ≤ A) (hq : Φ n ≤ q) :
    wideFactor n q M A ≤ factor (2+2*A) q := by
  have np : (0:ℝ) < n := by positivity
  have mp : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have le : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by by_cases h : M=0 <;> nlinarith)
  have sq : 2*(M:ℝ)^2*q/n ≤ 2*q := (div_le_iff₀ np).mpr (by
    linarith only [mul_le_mul_of_nonneg_right mp (Nat.cast_nonneg (α:=ℝ) q)])
  have step : (M:ℝ)*q/n ≤ q := (div_le_iff₀ np).mpr (by
    linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) q)])
  unfold wideFactor factor
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [sq, mul_le_mul_of_nonneg_left step ha,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) ha]

theorem volume (deg : Degree n L (2+2*A) m) (ha : 0 ≤ A) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (room : 2^q ≤ N) :
    area g.F.I g.F.x g.F.y * factor (2+2*A) q ≤ (N:ℝ)^(4*m) := by
  obtain ⟨i,x,y,_⟩ := g.dimensions (deg.reduce (by linarith)) lo hi room
  have f : factor (2+2*A) q ≤ (N:ℝ)^m := by
    have c : factor m q = ((2:ℝ)^q)^m := by
      rw [factor,mul_comm,← Nat.cast_mul,Real.rpow_natCast,pow_mul]
    refine (raise_cost deg.size _).trans ?_
    rw [c]
    exact_mod_cast Nat.pow_le_pow_left room m
  unfold area
  have p : g.F.I*(g.F.x*g.F.y) ≤ N^m*(N^m*N^m) := Nat.mul_le_mul i (Nat.mul_le_mul x y)
  have h : (g.F.I:ℝ)*(g.F.x*(g.F.y:ℝ)) ≤ (N:ℝ)^m*((N:ℝ)^m*(N:ℝ)^m) := by exact_mod_cast p
  refine (mul_le_mul h f nonneg (by positivity)).trans_eq ?_
  rw [mul_comm 4 m, pow_mul]
  ring


end Tilting
end ThinMatmul.BudgetTransfer
