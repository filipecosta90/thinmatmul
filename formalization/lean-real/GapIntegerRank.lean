import RamMeasured
import GapUniversal
import BoundaryScale
import TiltFillFloor

/-! The near-minimal product budget is computed by shifting an
integer. It uses the outer area and the scale, never the real gap.
The rounding loss is at most a factor four on the excess. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.WordRAM.ThinRank
open Real Cascade Filter
variable {A m n : ℕ}

def cut (n A : ℕ) := A.log2 / (4*n^3)
def allowance (n A : ℕ) := 2 ^ (A.log2+1-cut n A)
def limit (m n A : ℕ) := A + m * allowance n A

theorem shift_bounds (hn : 0 < n) (ha : 0 < A) :
    (cut n A : ℝ) ≤ lg A / (4*n^3) ∧
    lg A / (4*n^3) ≤ (cut n A : ℝ) + 1 := by
  have v : 0 < 4*n^3 := by positivity
  have low : (cut n A)*(4*n^3) ≤ A.log2 := Nat.div_mul_le_self _ _
  have high : A.log2 < (cut n A+1)*(4*n^3) := by
    unfold cut
    rw [Nat.succ_mul,Nat.mul_comm (A.log2 / (4*n^3))]
    have t := Nat.mod_lt A.log2 v
    have e := Nat.mod_add_div A.log2 (4*n^3)
    omega
  have lo : (A.log2:ℝ) ≤ lg A := log_cap ha
  have hi : lg A < ((A.log2+1:ℕ):ℝ) := by
    by_contra! e
    have := floor_cap ha e
    omega
  rw [le_div_iff₀ (by positivity : (0:ℝ)<4*n^3),div_le_iff₀ (by positivity : (0:ℝ)<4*n^3)]
  exact ⟨le_trans (by exact_mod_cast low) lo,
    hi.le.trans (by exact_mod_cast Nat.succ_le_of_lt high)⟩

noncomputable def decay (n A : ℕ) := (2:ℝ)^(-(lg A / (4*n^3)))

theorem allowance_bounds (hn : 0 < n) (ha : 0 < A) :
    A*decay n A ≤ (allowance n A:ℝ) ∧
      (allowance n A:ℝ) ≤ 4*A*decay n A := by
  have fits : cut n A ≤ A.log2+1 := (Nat.div_le_self _ _).trans (Nat.le_succ A.log2)
  have a := log_cap ha
  have lo : (A.log2:ℝ) ≤ lg A := a
  have hi : lg A < (A.log2:ℝ)+1 := by
    by_contra! e
    have eq : ((A.log2+1:ℕ):ℝ) ≤ logb 2 A := by push_cast;exact e
    have := floor_cap ha eq
    omega
  have v := shift_bounds hn ha
  have eq : (allowance n A:ℝ) = (2:ℝ)^((A.log2:ℝ)+1-cut n A) := by
    rw [allowance,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_sub fits,
      Nat.cast_add,Nat.cast_one]
  have first : (A:ℝ)*decay n A = (2:ℝ)^(lg A + -(lg A / (4*n^3))) := by
    rw [Real.rpow_add (by norm_num : 0 < (2:ℝ)),recover ha];rfl
  rw [eq,mul_assoc (4:ℝ),first,show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
  constructor <;> exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end ThinMatmul.WordRAM.ThinRank
