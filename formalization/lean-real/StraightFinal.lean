import StraightRates
import CurveItinerary

namespace ThinMatmul.Aspect
open Real (logb)
open Straight (MM)

theorem all_dimensions : ∃ D : ℝ, 1 ≤ D ∧ AnyShape D := by
  obtain ⟨N,_,v⟩ := Scale.itinerary (C:=150001) le_rfl
  obtain ⟨D,h⟩ := Scale.from_itinerary (by decide) v
  refine ⟨max 1 D,le_max_left ..,?_⟩
  intro s a b c order
  obtain ⟨P,ok,q⟩ := h s a b c order
  exact ⟨P,ok,q.trans (exp_mono (add_le_add_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith [s.err_nonneg])) _))⟩

theorem growing_shapes :
    ∃ D : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ∃ s : Size, [logb 2 x,logb 2 y,logb 2 z].Perm [s.a,s.b,s.c] ∧
        ∃ P : MM x y z, P.Correct ∧ (P.work:ℝ) ≤ 2^(s.x + D*(1+s.err)) := by
  obtain ⟨D,_,T⟩ := all_dimensions
  exact ⟨D,fun _ _ _ => T.dimensions⟩

theorem fixed_shapes :
    ∃ D : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      (a ≤ C ∧ b ≤ C ∧ c ≤ C) → ∀ N : ℝ, 1 < N → 2*C+2 ≤ logb 2 N →
        ∃ P : MM ⌈N^a⌉₊ ⌈N^b⌉₊ ⌈N^c⌉₊, P.Correct ∧
          (P.work:ℝ) ≤ N^(Shape.omega a b c + D*(1+4*C)*(logb 2 (logb 2 N)/logb 2 N)^(2/5:ℝ)) := by
  obtain ⟨D,h,T⟩ := all_dimensions
  exact ⟨D,fun _ hc _ _ _ ha hb hz e _ => T.fixed (by linarith) hc ha hb hz e⟩

end ThinMatmul.Aspect
