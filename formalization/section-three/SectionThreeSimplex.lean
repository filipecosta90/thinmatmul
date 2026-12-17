import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-! Integrate a continuous reward over the gaps between ordered clock
points. The last gap receives the unused time. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section

def bump (i : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => x j + if j = i then t else 0

theorem bump_cont {P : Type} [TopologicalSpace P] {t : P → ℝ} {x : P → Fin 3 → ℝ}
    (i : Fin 3) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun p => bump i (t p) (x p)) := by
  apply continuous_pi
  intro j
  have hj := (continuous_apply j).comp hx
  by_cases h : j = i
  · simp only [bump,ite_eq_left h]
    exact hj.add ht
  · simpa only [bump,ite_eq_right h,add_zero,Function.comp_def] using hj

def vol (f : (Fin 3 → ℝ) → ℝ) : List (Fin 3) → (Fin 3 → ℝ) → ℝ → ℝ
  | [], _, _ => 0
  | [i], x, T => f (bump i T x)
  | i::j::s, x, T => ∫ t in (0:ℝ)..T, vol f (j::s) (bump i t x) (T-t)

variable {f : (Fin 3 → ℝ) → ℝ}

theorem vol_cont (hf : Continuous f) (s : List (Fin 3)) :
    Continuous (fun p : (Fin 3 → ℝ) × ℝ => vol f s p.1 p.2) := by
  induction s with
  | nil => exact continuous_const
  | cons i s ih =>
    cases s with
    | nil => exact hf.comp (bump_cont i continuous_snd continuous_fst)
    | cons j s =>
      let g (p : (Fin 3 → ℝ) × ℝ) (t : ℝ) := vol f (j::s) (bump i t p.1) (p.2-t)
      have hg : Continuous (Function.uncurry g) :=
        ih.comp ((bump_cont i continuous_snd (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := 0) hg continuous_snd

end
end ThinMatmul.Border.Refresh.Poisson
