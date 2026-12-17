import SectionThreeHalfBudget

/-! A prefix that can still succeed determines a key large enough for
the next adaptive group. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
open Fine (pow lg grid height)
open Rate (ell)
open Tail.Toss.Root (factor slope)
variable {x δ ρ R : ℝ} {n d q j T e t : ℕ} {V W : Box}
    {a b z : Tail.Jobs} {w : List Bool}

theorem Budget.fund (h : Budget x δ R n d q T)
    (init : Fine.Seed V ρ d (2*d) (Flex.c δ))
    (lo : 4*ell x ≤ j) (cost : T*j ≤ T*(4*ell x+1)+(0+e)) (top : e ≤ n)
    (clock : t ≤ q)
    (dr : (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2)
    (close : Close (grid (ell x)) t V W (scores b w))
    (gain : ∀ i, slope δ*e - factor δ*ell x ≤ scores b w i)
    (up : ∀ i, scores b w i ≤ 4*n) :
    Space (grid (ell x)) (height (ell x) j) (Fine.bound (ell x)) [(a,j)] W := by
  have loc := h.local_spec cost top lo
  have l := Fine.big h.hi
  have hl : 1 ≤ (ell x:ℝ) := by linarith
  have ql := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) h.qp
  have drift1 : drift (grid (ell x)) [(a,j)].length = 10*ell x+7 := by
    simp only [drift,List.length_singleton,Nat.cast_one,one_mul]
    rw [show logb 2 (grid (ell x)) = _ from Fine.grid_log]
  have err (i : Fin 3) : |lg (W i)-lg (V i)-scores b w i| ≤ 12*q*ell x := by
    have e := (close i).2.trans dr
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr clock)
      (Nat.cast_nonneg (α:=ℝ) (ell x))
    unfold Grid.debit at e
    rw [show logb 2 (grid (ell x)) = _ from Fine.grid_log,abs_le] at e
    rw [abs_le]
    unfold lg
    split at e <;> constructor <;> linarith only [e.1,e.2,ql,a,l,
      Nat.cast_nonneg (α:=ℝ) t,show 0 ≤ (t:ℝ)*ell x by positivity]
  intro i
  refine ⟨(close i).1,?_,?_⟩
  · rw [drift1]
    change 2*lg _ + _ ≤ lg _
    rw [Fine.height_log]
    linarith only [(abs_le.mp (err i)).1, gain i, (init.size i).1, h.local_bound cost, h.safe,
      mul_le_mul_of_nonneg_right h.pace (Nat.cast_nonneg (α:=ℝ) e),
      mul_le_mul_of_nonneg_right h.dev (Nat.cast_nonneg (α:=ℝ) (ell x)),
      mul_nonneg h.gain.le (Nat.cast_nonneg (α:=ℝ) e), ql,l]
  · rw [drift1, show spent [(a,j)] = j by simp [spent]]
    change lg _ + _ + _ ≤ _
    linarith only [(abs_le.mp (err i)).2, (init.size i).2, up i,
      Nat.cast_le (α:=ℝ) |>.mpr h.dn, h.size, loc.headroom, loc.reserve,
      le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) j) hl,
      Nat.cast_nonneg (α:=ℝ) j, ql,l]

theorem past_bound (step : a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n))
    (ok : ∀ u ∈ a, 0<u.1 ∧ 2*u.1≤1)
    (split : a = z ++ b) (len : w.length = (Tail.moves b).length) :
    ∀ i, scores b w i ≤ 4*n := by
  have y : ∀ u ∈ b, 0<u.1 ∧ 2*u.1≤1 :=
    fun u m => ok u (by rw [split];exact List.mem_append_right _ m)
  have pos : 0 ≤ (z.map Prod.fst).sum := by
    apply List.sum_nonneg
    intro t mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact (ok u (by rw [split];exact List.mem_append_left _ hu)).1.le
  intro i
  refine (bits_bound b y w len i none).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have e := Global.region_split ((n-1).log2+1) 0 n
  rw [Nat.zero_add,Dyadic.schedule,List.nil_append] at e
  rw [split,List.map_append,Tail.Toss.wide,e] at step
  have sum := congrArg List.sum step
  rw [List.sum_append] at sum
  exact (le_add_of_nonneg_left pos).trans (sum.le.trans (Global.region_sum ..))

end ThinMatmul.Border.Grow.Half
end
