import CurveAccounts
import StraightItinerary

/-! The principal for an axis is proportional to that axis' own gain.
Thus even a small gain can fund the next run without a uniform positive
lower bound independent of the aspect ratio. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open SingleRun (first second last mesh loan)
open Population (ell r)
open Real (log logb)
open Scale (Loan capital)
open Scale.Loan (roll)
noncomputable section
variable {n d C : ℕ} {z : Leg → ℝ} {ts us vs : List Loan}

theorem funds (hn : 257 ≤ n) (hu : d ≤ n^5) (hd : n*r n*ell n ≤ d) (hc : 150001 ≤ C)
    (tiny : (4*loan 300000 n)^3 ≤ n^2)
    (a : Plays n d) (aa : Stable z a.a) (bb : Stable z a.b) (cc : Stable z a.c)
    (al : Aligneds a.a d z ts) (bl : Aligneds a.b d z us) (cl : Aligneds a.c d z vs)
    (i : Leg) (rate_le : rate z i ≤ 1) :
    0 < roll n (capital C d) (ts++us++vs) (idx i) ∧
    |logb 2 (roll n (capital C d) (ts++us++vs) (idx i):ℝ) - 2*rate z i*n*d| ≤
      ((C:ℝ)+150000)*d := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have part := (SingleRun.partition (by omega : 8 ≤ n) nd).total
  obtain ⟨low,mid,high⟩ := SingleRun.loans (by omega : 8 ≤ n) nd tiny
  have g := (rate_floor hn (aa.floor i)).1
  have init : rate z i * first n d * (loan 300000 n:ℝ) ≤ d := by
    rw [mul_assoc]
    apply (mul_le_of_le_one_left (by positivity) rate_le).trans
    exact_mod_cast low
  have next : rate z i * second n d * (loan 300000 n:ℝ) ≤ rate z i*n*first n d := by
    rw [mul_assoc,mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast mid) g
  have tail : rate z i * last n d * (loan 300000 n:ℝ) ≤ rate z i*n*second n d := by
    rw [mul_assoc,mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast high) g
  have budget := mul_le_mul_of_nonneg_right (show (150001:ℝ) ≤ C by exact_mod_cast hc)
    (Nat.cast_nonneg (α:=ℝ) d)
  have gain : 0 ≤ rate z i*n*first n d := by positivity
  have zer := Nat.cast_nonneg (α:=ℝ) d
  have start : logb 2 (capital C d (idx i):ℝ) = (C:ℝ)*d := RunLoans.capital C d
  obtain ⟨pa,ea⟩ := account (V:=capital C d) hn hu hd (by omega) i aa al (Nat.two_pow_pos _)
    (by rw [start]; linarith only [budget,init,zer])
  rw [start] at ea
  obtain ⟨pb,eb⟩ := account hn hu hd (by omega) i bb bl pa
    (by linarith only [next,(abs_le.mp ea).1,budget,zer])
  obtain ⟨pc,ec⟩ := account hn hu hd (by omega) i cc cl pb
    (by linarith only [tail,(abs_le.mp ea).1,(abs_le.mp eb).1,budget,gain,zer])
  rw [Loan.roll_append,Loan.roll_append]
  refine ⟨pc,?_⟩
  have sum : (first n d:ℝ)+second n d+last n d = 2*(d:ℝ) := by exact_mod_cast part
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ea,abs_le.mp eb,abs_le.mp ec,
    congrArg (fun w => rate z i*n*w) sum, show 0 ≤ (C:ℝ)*d by positivity]

end
end ThinMatmul.Aspect.Splits
