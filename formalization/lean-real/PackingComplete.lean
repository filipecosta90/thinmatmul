import TiltPacked
import LivePath
import LowerArea

/-! Lemma F.2. Both sides of the area bound hold for the same
unrounded layout. Its dimensions are chosen before the transform orders. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ThinMatmul.RunLoans
open Real SingleRun BudgetTransfer ShortListScale
open Population (r ell)
noncomputable section

def rootArea (K n d : ℕ) :=
  Spare.initial K n d * 2^(2*K*d) * 2^(2*n*d)

theorem packing_batches {δ : ℝ} {K : ℕ} (hp : 0 < δ) (hh : δ ≤ 1/2) (hk : 184921 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ →
      ∀ hn : 513 ≤ n, ∃ z : Adaptive, z.M n = 0 ∧
      ∀ d, Φ n ≤ d → d ≤ n^5 →
        let a := Adaptive.traces hn d z
        let loss := logb 2 ((rootArea K n d:ℝ)/(finalArea K a:ℝ))
        Nonempty (Packed K a false) ∧
        DimensionsAt ρ K a ∧
        0 < actualCopies K a ∧
        |logb 2 (actualCopies K a) - 2*K*d*scale n| ≤ 10264*d ∧
        0 ≤ loss ∧ loss ≤ 20000*(Φ n:ℝ) ∧
        final K a 0 ≤ min (final K a 1) (final K a 2) ∧
        initialSlots K n d ≤ 2^(20000*Φ n)*finalArea K a := by
  obtain ⟨N,start⟩ := choose_traces hp hh hk
  refine ⟨N,?_⟩
  intro n large ρ lo hi hn
  obtain ⟨z,hz,g⟩ := start n large ρ lo hi hn 0 (by simp)
  refine ⟨z,hz,?_⟩
  intro d hd hu
  let a := Adaptive.traces hn d z
  obtain ⟨paid,est,fin,fit⟩ := g d hd hu
  have depth : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have k : 10504 ≤ K := by omega
  obtain ⟨path,_⟩ := LiveCap.live_path hn depth hu z
  let b : Packed K a false := ⟨path,by omega,paid,by simp⟩
  obtain ⟨pos,top,bot⟩ := run_bounds_general (z.hm n) hn k depth hu a
  obtain ⟨size,_,area⟩ := tilt_area (z:=z) hn hd hu k paid fin
  have ratio : 1 ≤ (rootArea K n d:ℝ)/(finalArea K a:ℝ) :=
    (one_le_div (by positivity)).mpr (Nat.cast_le.mpr b.lower_core)
  have zero : (n-1)/n = 0 := Nat.div_eq_of_lt (by omega)
  have cost : tiltBits n d (z.M n) = 20000*Φ n := by simp [hz,tiltBits,zero]
  rw [cost] at area
  refine ⟨⟨b⟩,est,pos,?_,logb_nonneg (by norm_num) ratio,?_,fit,area⟩
  · rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d]
  have exactSize : rootArea K n d ≤ initialSlots K n d := by
    have le := (Spare.three_runs a (by omega) (z.hm n) depth hu k).2.1
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
  have upper : (rootArea K n d:ℝ)/(finalArea K a:ℝ) ≤ (2:ℝ)^(20000*Φ n) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast exactSize.trans area)
  have bound := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    ((by norm_num : (0:ℝ)<1).trans_le ratio) upper
  rw [logb_pow,show logb 2 2 = 1 by
    rw [logb,div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'],mul_one] at bound
  simpa using bound

end
end ThinMatmul.RunLoans

