import SectionThreeSteerBounds
import SectionThreeSteerFlex

/-! Advance the strip estimates along a retained history. Each of
its t groups increases Δ by log₂ F, where F is the rounding grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border.Grow.Steer
open Paired Real
open Fine (lg grid)
open Rate (ell)
open Tail.Toss.Root (factor slope occupation Pass)
variable {δ R A Z D x ρ T Δ : ℝ} {d s w i n t j : ℕ} {V W : Box}
    {a : Tail.Jobs} {b : List Bool}

theorem step (h : Config δ R A Z D x ρ d) (st : State δ R A Z x ρ d s w i V T Δ)
    (half : n=w/2) (dw : d≤w) (jp : 1≤j) (jl : j≤ell x)
    (times : a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n))
    (ok : ∀ z ∈ a, 0 < z.1 ∧ 2*z.1 ≤ 1)
    (len : b.length = (Tail.moves a).length)
    (pass : Pass n (Flex.choose δ x ρ Δ w V) (slope δ) (factor δ) (ell x) a b)
    (ht : (t:ℝ) ≤ R*j*ell x)
    (dr : (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2)
    (close : Close (grid (ell x)) t V W (scores a b)) :
    State δ R A Z x ρ d (s+n) (w-n) (i+j) W (T+occupation a b) (Δ+shift (ell x) t) := by
  have l := Fine.big h.hl
  have rp : 1≤R*j := one_le_mul_of_one_le_of_one_le h.rp (by exact_mod_cast jp)
  have err (k : Fin 3) : |lg (W k)-lg (V k)-scores a b k| ≤ 12*R*j*(ell x:ℝ)^2 :=
    (point_error rp h.hl ht dr close k).trans_eq (by ring)
  have drift (k : Tail.Mark) : |lg (W (Global.rewardLeg k))-lg (V (Global.rewardLeg k))-
      Tail.bits a b k| ≤ 12*R*j*(ell x:ℝ)^2 := by
    have z := err (Global.rewardLeg k)
    unfold scores at z
    rw [bits_score a ok b len k none] at z
    exact z
  have charge := gain h half dw jl
  refine ⟨?_, next_width h st half dw jp pass drift,?_,fun k => (close k).1,?_,?_⟩
  · have stage : Flex.n d w w = w/2 := min_eq_right (by omega)
    have control := Flex.steer_balance st.balance h.sc h.lo h.hi h.big dw
      (by linarith : 1 ≤ (ell x:ℝ)) stage (f:=Tail.bits a b (some false)) (W:=W)
      (Δ':=Δ+shift (ell x) t)
    rw [stage,←half] at control
    exact control (le_trans (le_add_of_nonneg_right (abs_nonneg _)) pass.near)
      (unshift dr ok len close)
  · have duration : Tail.Toss.length (a.map Prod.fst) = n := by
      have eq := Occupancy.times_total n
      rw [Tail.Toss.times,List.map_reverse,List.sum_reverse] at eq
      rw [times]
      exact eq
    have earn (k : Tail.Mark) : Flex.c δ*((d:ℝ)+↑(s+n)) ≤ lg (W (Global.rewardLeg k)) := by
      have good := pass.prefix a [] rfl k
      rw [duration] at good
      rw [Nat.cast_add]
      linarith only [charge.1,good,(abs_le.mp (drift k)).1,st.lower (Global.rewardLeg k)]
    intro k
    fin_cases k
    · exact earn none
    · exact earn (some true)
    · exact earn (some false)
  · intro k
    rw [Nat.cast_add]
    linarith only [st.up k,(abs_le.mp (err k)).2,charge.2,score_upper times ok len k]
  · rw [shift,show logb 2 (grid (ell x)) = _ from Fine.grid_log,Nat.cast_add]
    exact ⟨add_nonneg st.debit.1 (by positivity),by
      linarith only [st.debit.2,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (ell x))]⟩

end ThinMatmul.Border.Grow.Steer
end
