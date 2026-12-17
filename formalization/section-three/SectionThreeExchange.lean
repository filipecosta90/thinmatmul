import SectionThreeSimplex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Exchange consecutive spacings. Internal gaps use Fubini on a
triangle. The last two exchange by reflecting their common interval. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.Border.Refresh.Poisson
open MeasureTheory Set
noncomputable section
variable {T : ℝ} {f : (Fin 3 → ℝ) → ℝ} {s r : List (Fin 3)}

private theorem slice (g : ℝ → ℝ) (ht : 0 ≤ T) {u : ℝ} (hu : u ∈ uIcc 0 T) :
    (∫ t in (0:ℝ)..T, if u+t ≤ T then g t else 0) = ∫ t in (0:ℝ)..(T-u), g t := by
  rw [uIcc_of_le ht] at hu
  have eq : (fun t => if u+t ≤ T then g t else 0) = (Iic (T-u)).indicator g := by
    funext t
    simp only [indicator, mem_Iic, le_sub_iff_add_le, add_comm t u]
  rw [eq, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2),
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right (sub_le_self _ hu.1)]

theorem triangle_swap {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (ht : 0 ≤ T) :
    (∫ u in (0:ℝ)..T, ∫ t in (0:ℝ)..(T-u), g u t) =
      ∫ t in (0:ℝ)..T, ∫ u in (0:ℝ)..(T-t), g u t := by
  let h (u t : ℝ) := if u+t ≤ T then g u t else 0
  have compact : IntegrableOn (Function.uncurry g) (uIoc 0 T ×ˢ uIoc 0 T) volume := by
    rw [uIoc_of_le ht]
    refine (hg.integrableOn_Icc (a:=(0,0)) (b:=(T,T))).mono_set ?_
    intro p hp
    exact ⟨⟨hp.1.1.le,hp.2.1.le⟩,hp.1.2,hp.2.2⟩
  have ready : IntegrableOn (Function.uncurry h) (uIoc 0 T ×ˢ uIoc 0 T) volume := by
    have meas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ T} :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have eq : Function.uncurry h =
        {p : ℝ × ℝ | p.1 + p.2 ≤ T}.indicator (Function.uncurry g) := by
      ext p
      simp only [Function.uncurry, h, indicator, mem_ofPred_eq]
    rw [eq]
    exact Integrable.indicator compact meas
  refine Eq.trans ?_ ((intervalIntegral_intervalIntegral_swap ready).trans ?_)
  · exact intervalIntegral.integral_congr (fun u hu => (slice (g u) ht hu).symm)
  apply intervalIntegral.integral_congr
  intro t ht'
  simp only [h,add_comm _ t]
  exact slice (fun u => g u t) ht ht'

theorem bump_swap (i j : Fin 3) (u t : ℝ) (x : Fin 3 → ℝ) :
    bump j t (bump i u x) = bump i u (bump j t x) := by
  funext a
  exact add_right_comm _ _ _

theorem vol_swap (hf : Continuous f) (i j : Fin 3) (s : List (Fin 3))
    (x : Fin 3 → ℝ) (ht : 0 ≤ T) :
    vol f (i::j::s) x T = vol f (j::i::s) x T := by
  cases s with
  | nil =>
    let g (t : ℝ) := f (bump i (T-t) (bump j t x))
    have reflect := intervalIntegral.integral_comp_sub_left (a:=0) (b:=T) g T
    rw [sub_self,sub_zero] at reflect
    refine Eq.trans ?_ reflect
    rw [vol]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g,vol,sub_sub_cancel,bump_swap i j]
  | cons k s =>
    let g (u t : ℝ) := vol f (k::s) (bump j t (bump i u x)) (T-u-t)
    have hg : Continuous (Function.uncurry g) :=
      (vol_cont hf (k::s)).comp
        ((bump_cont j continuous_snd (bump_cont i continuous_fst continuous_const)).prodMk
          ((continuous_const.sub continuous_fst).sub continuous_snd))
    simp only [vol]
    refine (triangle_swap hg ht).trans ?_
    apply intervalIntegral.integral_congr
    intro t _
    apply intervalIntegral.integral_congr
    intro u _
    simp only [g,bump_swap i j,sub_right_comm T u t]

theorem vol_perm (hf : Continuous f) (perm : s.Perm r) (x : Fin 3 → ℝ)
    {T : ℝ} (ht : 0 ≤ T) : vol f s x T = vol f r x T := by
  induction perm generalizing x T with
  | nil => rfl
  | swap i j s => exact vol_swap hf j i s x ht
  | trans _ _ ih₁ ih₂ => exact (ih₁ x ht).trans (ih₂ x ht)
  | @cons i s r e ih =>
    have len := e.length_eq
    cases s <;> cases r
    · rfl
    · simp at len
    · simp at len
    rw [vol,vol]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le ht] at ht'
    exact ih _ (sub_nonneg.mpr ht'.2)

end
end ThinMatmul.Border.Refresh.Poisson
