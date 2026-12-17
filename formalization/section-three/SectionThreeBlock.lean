import SectionThreeHit

/-! An ordered block of equal labels before a nonempty suffix. Only the
sum of the lengths in the block changes the initial vector of the suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.Border.Refresh.Poisson
open intervalIntegral
noncomputable section
variable {T C b l : ℝ} {x : Fin 3 → ℝ} {i : Fin 3} {s : List (Fin 3)}
    {f : (Fin 3 → ℝ) → ℝ}

private theorem kernel_cont (a : ℕ) (b C : ℝ) :
    Continuous (fun t => simplex a (b-t)*C) :=
  ((simplex_cont a).comp (continuous_const.sub continuous_id)).mul continuous_const

private theorem kernel_sum (a : ℕ) (b C : ℝ) :
    (∫ t in (0:ℝ)..b, simplex a (b-t)*C) = simplex (a+1) b*C := by
  rw [integral_mul_const,integrate_simplex]

/-- A uniform lower bound on the whole interval of total lengths. -/
theorem block_full (hf : Continuous f) (pos : ∀ x, 0 ≤ f x) (ne : s ≠ [])
    (a : ℕ) (bp : 0 ≤ b) (le : b ≤ T)
    (tail : ∀ t, 0 ≤ t → t ≤ b → C ≤ vol f s (bump i t x) (T-t)) :
    simplex a b * C ≤ vol f (List.replicate a i ++ s) x T := by
  induction a generalizing x T b with
  | zero => simpa [simplex,show bump i 0 x = x by funext j; simp [bump]] using tail 0 le_rfl bp
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,← kernel_sum]
    refine le_trans ?_ (extend hf pos (List.append_ne_nil_of_right_ne_nil _ ne) bp le)
    refine integral_mono_on bp ((kernel_cont ..).intervalIntegrable _ _)
      ((slice_cont hf _ _ _ _).intervalIntegrable _ _) ?_
    intro t ht
    refine ih (sub_nonneg.mpr ht.2) (sub_le_sub_right le t) ?_
    intro u hu hun
    rw [bump_add,←sub_add_eq_sub_sub]
    exact tail _ (add_nonneg ht.1 hu) (by linarith)

/-- If the total must be between l and b, the excluded volume is the
simplex at l. On integrating the first gap, the exclusion matters only
up to l. -/
theorem block_between (hf : Continuous f) (pos : ∀ x, 0 ≤ f x) (ne : s ≠ [])
    (a : ℕ) (lp : 0 ≤ l) (lb : l ≤ b) (le : b ≤ T)
    (tail : ∀ t, l ≤ t → t ≤ b → C ≤ vol f s (bump i t x) (T-t)) :
    (simplex a b - simplex a l)*C ≤ vol f (List.replicate a i ++ s) x T := by
  induction a generalizing x T b l with
  | zero => simpa [simplex] using vol_pos hf pos s x (lp.trans (lb.trans le))
  | succ a ih =>
    let G := fun t => vol f (List.replicate a i ++ s) (bump i t x) (T-t)
    have gc : Continuous G := slice_cont hf _ _ _ _
    have bc := kernel_cont a b C
    have lc := kernel_cont a l C
    have first : (∫ t in (0:ℝ)..l, simplex a (b-t)*C) -
        (∫ t in (0:ℝ)..l, simplex a (l-t)*C) ≤ ∫ t in (0:ℝ)..l, G t := by
      rw [← integral_sub (bc.intervalIntegrable _ _) (lc.intervalIntegrable _ _)]
      refine integral_mono_on lp ((bc.sub lc).intervalIntegrable _ _)
        (gc.intervalIntegrable _ _) ?_
      intro t ht
      change simplex a (b-t)*C - simplex a (l-t)*C ≤ _
      rw [← sub_mul]
      refine ih (sub_nonneg.mpr ht.2) (sub_le_sub_right lb t) (sub_le_sub_right le t) ?_
      intro u hu hun
      rw [bump_add,←sub_add_eq_sub_sub]
      exact tail _ (by linarith) (by linarith)
    have last : (∫ t in l..b, simplex a (b-t)*C) ≤ ∫ t in l..b, G t := by
      refine integral_mono_on lb (bc.intervalIntegrable _ _) (gc.intervalIntegrable _ _) ?_
      intro t ht
      refine block_full hf pos ne a (sub_nonneg.mpr ht.2) (sub_le_sub_right le t) ?_
      intro u hu hun
      rw [bump_add,←sub_add_eq_sub_sub]
      exact tail _ (le_add_of_le_of_nonneg ht.1 hu) (by linarith)
    rw [List.replicate_succ,List.cons_append]
    refine le_trans ?_ (extend hf pos (List.append_ne_nil_of_right_ne_nil _ ne) (lp.trans lb) le)
    rw [sub_mul,← kernel_sum,← kernel_sum,
      ← integral_add_adjacent_intervals (bc.intervalIntegrable 0 l) (bc.intervalIntegrable l b),
      ← integral_add_adjacent_intervals (gc.intervalIntegrable 0 l) (gc.intervalIntegrable l b),
      add_sub_right_comm]
    exact add_le_add first last

theorem block (hf : Continuous f) (pos : ∀ x, 0 ≤ f x) (ne : s ≠ [])
    {C b : ℝ} (cp : 0 ≤ C) (a : ℕ) (bp : 0 ≤ b) (le : b ≤ T)
    (tail : ∀ t, 0 ≤ t → t ≤ b → b-4 ≤ t → C ≤ vol f s (bump i t x) (T-t)) :
    (simplex a b * hitRatio a b) * C ≤ vol f (List.replicate a i ++ s) x T := by
  by_cases h : b ≤ 4
  · rw [hitRatio,ite_eq_left h,mul_one]
    exact block_full hf pos ne a bp le fun t ht ht' => tail t ht ht' (by linarith)
  have bl : 0 < b := by linarith
  have lp : 0 ≤ b-4 := by linarith
  have identity : simplex a b * hitRatio a b = simplex a b - simplex a (b-4) := by
    rw [hitRatio,ite_eq_right h,show 1-4/b = (b-4)/b by rw [sub_div,div_self bl.ne'],
      mul_sub,mul_one,div_pow]
    unfold simplex
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (pow_ne_zero a bl.ne')]
  refine (mul_le_mul_of_nonneg_right identity.le cp).trans ?_
  exact block_between hf pos ne a lp (by linarith) le
    fun t ht ht' => tail t (lp.trans ht) ht' ht

end
end ThinMatmul.Border.Refresh.Poisson
