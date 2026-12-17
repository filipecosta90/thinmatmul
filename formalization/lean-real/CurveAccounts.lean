import CurveTotals

/-! Every group sees enough input coordinates to issue its principal.
This statement is for one axis and allows arbitrary incoming dot lengths. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open SingleRun (mesh loan)
open Population (ell r)
open Real (log logb)
open Scale (Loan)
open PackedBranch (Dots)
noncomputable section
variable {n d s : ℕ} {T : Table s n} {z : Leg → ℝ} {ts : List Loan} {V : Dots}

theorem account (hn : 257 ≤ n) (hu : d ≤ n^5)
    (hd : n*r n*ell n ≤ d) (hs : s ≤ 2*d) (i : Leg)
    (ok : Stable z T) (a : Aligneds T d z ts) (hp : 0 < V (idx i))
    (budget : rate z i*s*(loan 300000 n:ℝ) + 50000*d ≤ logb 2 (V (idx i):ℝ)) :
    0 < Loan.roll n V ts (idx i) ∧
    |logb 2 (Loan.roll n V ts (idx i):ℝ) - logb 2 (V (idx i):ℝ) - rate z i*n*s| ≤ 50000*d := by
  have g := (rate_floor hn (ok.floor i)).1
  have nr : n*r n ≤ d := (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans hd
  have dp : (1:ℝ) ≤ d := by
    exact_mod_cast (Nat.mul_pos (show 0 < n by omega) (Population.mesh_size hn).1).trans_le nr
  have cap' : (cap n d s (rate z i):ℝ) ≤ 101*d + rate z i*s*(loan 300000 n:ℝ) := by
    rw [cap]
    push_cast
    linarith only [dp,Nat.ceil_lt_add_one (by positivity :
      0 ≤ rate z i*s*(loan 300000 n:ℝ))]
  have p : 0 < log 2 := by linarith [RunLoans.half_log]
  have f := fee_bound T hn hu hd hs
  rw [logb,le_div_iff₀ p] at budget
  have hlog := mul_le_mul_of_nonneg_left RunLoans.half_log (Nat.cast_nonneg (α:=ℝ) d)
  have room : log (principal n d s z (idx i):ℝ) + fees T (mesh n).reverse ≤ log (V (idx i):ℝ) := by
    rw [principal,axis_idx,RunLoans.binary]
    linarith only [f,mul_le_mul_of_nonneg_right cap' p.le,budget,hlog,dp]
  obtain ⟨positive,result⟩ := pay_many hn hu hs i a hp room
  refine ⟨positive,?_⟩
  rw [logb,logb,← sub_div,div_sub' p.ne',mul_comm (log 2),abs_div,abs_of_pos p,div_le_iff₀ p,
    abs_le]
  have e := earning ok hn i
  have s' : (s:ℝ) ≤ 2*d := by exact_mod_cast hs
  have nr' : (n:ℝ)*r n ≤ d := by exact_mod_cast nr
  constructor <;> linarith only [abs_le.mp result,abs_le.mp e,s',nr',hlog,f,dp]

end
end ThinMatmul.Aspect.Splits
