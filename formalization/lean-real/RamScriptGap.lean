import RamScriptSetup

/-! Fixed-gap uniformity of the small-template multiplier.
The integer scale may depend on the margin but not on the requested
dimensions. Its cost is bounded before the tensor power. -/
namespace ThinMatmul.WordRAM
noncomputable section
open Real Cascade BudgetTransfer ShortListScale
variable {δ : ℝ}

theorem covers_gap (hd : 0 < δ) (hs : δ ≤ 1/2) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (Y : ℝ), Covers δ ε m Y ∧
        ((1+2*m:ℕ):ℝ) ≤ (2:ℝ)^(R*penalty ε) := by
  obtain ⟨A,D,ha,_,N,build⟩ := three_step_script hd hs le_rfl
  let J := max 513 N
  let B := A+J+1
  have hb : 1 ≤ B := by unfold B;linarith [Nat.cast_nonneg (α:=ℝ) J]
  have ap0 : 0 ≤ A := zero_le_one.trans ha
  let R := 3 + A * shapeCost B
  have rp : 1 ≤ R := by unfold R;linarith [mul_nonneg ap0 (shapeCost_pos hb)]
  refine ⟨R,rp,?_⟩
  intro ε he hu
  let n := ⌈(A+J)/ε⌉₊
  have cut₀ : (A+J)/ε ≤ n := Nat.le_ceil _
  have low : J ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact le_trans ((le_div_iff₀ he).mpr (by
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) J) hu])) cut₀
  have high : (n:ℝ) ≤ B/ε := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A+J)/ε)).le.trans
    rw [show B=A+J+1 from rfl,add_div (A+J) 1]
    exact add_le_add_right (show 1 ≤ 1/ε from (le_div_iff₀ he).mpr (by linarith)) _
  have ample : A ≤ ε*n := by
    rw [mul_comm]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg J)).trans ((div_le_iff₀ he).mp cut₀)
  have sc := penalty_bound ((le_max_left 513 N).trans low) he hu hb high
  have hn : 0 < n := by unfold J at low;omega
  let H := factor A (Φ n)
  let m := ⌈H⌉₊
  refine ⟨m,3*(n:ℝ)*Φ n,?_,?_⟩
  case refine_2 =>
    have hp : 1 ≤ H := one_le_rpow (by norm_num) (by positivity)
    have hm : (m:ℝ) ≤ H+1 := (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le
    have price : 3 + A*(Φ n:ℝ) ≤ R*penalty ε := by
      unfold R
      rw [add_mul,mul_assoc A]
      exact add_le_add (by linarith [penalty_one he hu])
        (mul_le_mul_of_nonneg_left sc ap0)
    apply le_trans _ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) price)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
    unfold H factor at hp hm
    linarith
  intro a b c ap bp cp ρ x lo hi xp huge ea ec fit
  obtain ⟨_,_,upper,all⟩ := build n ((le_max_right 513 N).trans low) ρ x lo hi huge
  obtain ⟨w,wp,plan,bill,wide⟩ := all 0 (by simp)
  let q := SharpBoundary.quotient (184921:ℕ) D n x
  have margin : A*q ≤ ε*x := by
    have eq := mul_le_mul_of_nonneg_left upper (zero_le_one.trans ha)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < n)] at eq
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n)
    unfold q
    linarith only [eq,mul_le_mul_of_nonneg_right ample xp]
  have le : lg b ≤ κ ρ*x := fit.trans (mul_le_mul_of_nonneg_right (by linarith) xp)
  have ba := (lg_le bp ap).mp (by
    rw [← ea]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg (1-ρ)]) xp))
  have bc := (lg_le bp cp).mp (by
    rw [← ec]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg ρ]) xp))
  have bw : b ≤ w := by
    apply (lg_le bp wp).mp
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at wide
    unfold lg
    unfold lg at fit
    unfold q at margin
    linarith only [wide,margin,fit]
  have row : side (2*(1-ρ)) x = a := by rw [side,ea,recover ap,Nat.ceil_natCast]
  have col : side (2*ρ) x = c := by rw [side,ec,recover cp,Nat.ceil_natCast]
  subst a c
  refine ⟨⟨w,plan,bw⟩,ba,bc,?_⟩
  have size : vol x ≤ (side (2*(1-ρ)) x:ℝ)*side (2*ρ) x := by
    rw [vol,show 2*x=2*(1-ρ)*x+2*ρ*x by ring,rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  rw [wide_zero] at bill
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (m:ℝ)]
  exact bill.work.trans (mul_le_mul size (Nat.le_ceil _) (by unfold factor;positivity)
    (by positivity))

end
end ThinMatmul.WordRAM
