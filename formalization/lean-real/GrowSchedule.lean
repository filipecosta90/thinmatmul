import GrowSchedulePlan

/-! Bounds for the integer schedule at the unrounded target size x. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real

theorem ell_lower {x : ℝ} (hx : 0 ≤ x) :
    2+x ≤ (2:ℝ)^(Rate.ell x) := by
  rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  exact Nat.le_ceil _

theorem ell_bound {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : (n:ℝ) ≤ 2*x) :
    n.log2 ≤ Rate.ell x + 1 := by
  by_cases p : n=0
  · subst n; simp
  have h : n ≤ 2^(Rate.ell x + 1) := by
    have h : (n:ℝ) ≤ 2^(Rate.ell x + 1) := by
      rw [pow_succ]
      linarith only [hn,ell_lower hx]
    exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ((Nat.log2_self_le p).trans h)

theorem schedule {x : ℝ} {d : ℕ} (hx : 128 ≤ x) (hd : 12 ≤ d) (small : 16*(d:ℝ) ≤ x) :
    let W := ⌊2*x-2*d⌋₊
    let ns := plan d 0 W
    ns.length ≤ 10*Rate.ell x ∧ (∃ n ∈ ns, x/16 ≤ (n:ℝ)) ∧ ns.sum ≤ W ∧ W ≤ ns.sum+d := by
  let W := ⌊2*x-2*d⌋₊
  have pos : 0 ≤ x := by linarith
  have pd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have upper : (W:ℝ) ≤ 2*x-2*d := Nat.floor_le (by linarith)
  have lower : 2*x-2*d < (W:ℝ)+1 := Nat.lt_floor_add_one _
  have size : x ≤ (W:ℝ) := by linarith
  have ok : d ≤ W := Nat.cast_le.mp (show (d:ℝ) ≤ W by linarith)
  obtain ⟨len,low,high⟩ := capacity d 0 W hd
  refine ⟨?_,?_,low,high⟩
  · have a := ell_bound pos (n:=d+0+W) (by push_cast;linarith)
    have b := ell_bound pos (n:=W-1) ((Nat.cast_le.mpr (Nat.sub_le W 1)).trans (by linarith))
    have e : Rate.ell x ≠ 0 := by
      intro z
      have l := ell_lower pos
      rw [z,pow_zero] at l
      linarith
    change (plan d 0 W).length ≤ 10*Rate.ell x
    omega
  · obtain ⟨n,h,q⟩ := large_root d 0 W hd ok (by omega)
    have le : (W:ℝ) ≤ 9*(n:ℝ) := by exact_mod_cast (show W ≤ 9*n by omega)
    exact ⟨n,h,by linarith⟩

end ThinMatmul.Border.Grow
end
