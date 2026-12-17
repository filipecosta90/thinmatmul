import TossRootPrefix

/-! The integer mesh is exactly the ceiling-log schedule. At zero and
one interval the choice of mesh level has no effect on the pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}


theorem mesh_exact (n : ℕ) : wide n = Dyadic.schedule ⌈Real.logb 2 (n:ℝ)⌉₊ n := by
  rcases lt_or_ge n 2 with h|h
  · interval_cases n <;> rfl
  unfold wide
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  congr 1
  apply le_antisymm
  · apply Nat.lt_ceil.mpr
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) np,Real.rpow_natCast]
    exact_mod_cast (Nat.lt_of_le_of_lt (Nat.log2_self_le (show n-1 ≠ 0 by omega))
      (by omega : n-1<n))
  rw [Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) np,Real.rpow_natCast]
  exact_mod_cast (mesh_size n h).1

theorem regular (lo : 0≤σ) (hi : σ≤1) (n : ℕ) : Fine σ n (times n) := by
  rcases lt_or_ge n 2 with h|h
  · interval_cases n
    · change Fine σ 0 []
      refine ⟨lo,hi,by simp,by simp [length],by simp [squares]⟩
    have one : times 1 = [(1:ℝ)/2] := by
      change [(1:ℝ)/((2:ℕ):ℝ)] = _
      norm_num
    rw [one]
    refine ⟨lo,hi,?_,?_,?_⟩
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨lo,hi,by norm_num,by norm_num⟩
    · rw [Nat.cast_one]
      change -Real.log (1-1/2)/Real.log 2 + 0 = 1
      rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,neg_neg,
        div_self (Real.log_pos (by norm_num)).ne',add_zero]
    norm_num [squares]
  exact fine h lo hi

theorem budget_all (hx : 2≤x) (nx : (n:ℝ)≤x) :
    (((times n).length+1:ℕ):ℝ)*(6/x^12) ≤ 1/x^5 := by
  rcases lt_or_ge n 2 with h|h
  · have s : (times n).length ≤ (times 2).length := by interval_cases n <;> decide
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ s))
      (by positivity)) (budget hx le_rfl (by push_cast;exact hx : ((2:ℕ):ℝ)≤x))
  exact budget hx h nx

theorem failure (hd : 0<δ) (hx : 2≤x) (nx : (n:ℝ)≤x)
    (lo : δ≤σ) (hi : σ≤1-δ) (hl : Real.logb 2 (2+x) ≤ L) :
    targets σ (times n) (fun a => run (1/2) (moves a)
      (hit (fun w => ¬Pass n σ (slope δ) (factor δ) L a w))) ≤ 1/x^5 := by
  have h := regular (hd.le.trans lo) (by linarith : σ≤1) n
  have costs := (joint_failures h hx hl _).trans (budget_all hx nx)
  refine le_trans ?_ costs
  change joint σ (times n) (fun a =>
    hit (fun w => ¬Pass n σ (slope δ) (factor δ) L a w)) ≤ _
  apply joint_mono h.legal
  intro a ha w hw
  obtain ⟨non,full⟩ := failures_ok σ L (times n) ((times n).length+1) a w
  rw [hit]
  split
  · next bad =>
      exact full.resolve_left (fun calm =>
        bad (pass_of_calm h hd lo hi (by linarith [(log_controls hx hl).1]) ha hw calm))
  exact non

end
end ThinMatmul.Border.Tail.Toss.Root
