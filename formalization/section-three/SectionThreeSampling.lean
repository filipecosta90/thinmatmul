import SectionThreeRenewal
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! Observe the marked clock at the prescribed step boundaries.
The continuous score tests occupation times before sampling. -/
variable {c : Fin 3 → ℝ}
def test (c x : Fin 3 → ℝ) := max 0 (min 1 (25 - ∑ i, |x i - c i|))

theorem test_cont (c : Fin 3 → ℝ) : Continuous (test c) := by
  unfold test
  fun_prop

theorem test_pos (c x : Fin 3 → ℝ) : 0 ≤ test c x := le_max_left ..

theorem test_full {c x : Fin 3 → ℝ} (h : (∑ i, |x i - c i|) ≤ 24) : test c x = 1 := by
  rw [test,min_eq_left (by linarith),max_eq_right (by norm_num)]

def checkTime (c y : Fin 3 → ℝ) (ts : List ℝ) (o : Fin 3) (w : Path) : ℝ :=
  if ∀ j, |y j + occupation j ts o w - c j| ≤ 30 then 1 else 0

def sample (Z c y : Fin 3 → ℝ) (ts : List ℝ) (o : Fin 3) :=
  exp (spanTime ts) * expect Z ts (checkTime c y ts o)

theorem sample_pos (hz : Valid Z) (ht : Ready ts) (c y : Fin 3 → ℝ) (o : Fin 3) :
    0 ≤ sample Z c y ts o := by
  apply mul_nonneg (exp_pos _).le
  rw [← expect_const hz ts 0]
  apply expect_mono hz ht
  intro w _
  unfold checkTime
  split <;> norm_num

theorem check_cons (c y : Fin 3 → ℝ) (ts : List ℝ) (o j : Fin 3) (u : ℝ) (b : Bool) :
    (fun w => checkTime c y (u::ts) o ((j,b)::w)) =
    checkTime c (bump o (-log (1-u)) y) ts (if b then j else o) := by
  funext w
  simp only [checkTime,occupation_cons,bump,add_assoc]
  simp only [eq_comm (a:=o)]

theorem sample_cons (hz : Valid Z) (hu : u ≤ 1/2) (c y : Fin 3 → ℝ) (ts : List ℝ) (o : Fin 3) :
    sample Z c y (u::ts) o =
      sample Z c (bump o (-log (1-u)) y) ts o +
        (exp (-log (1-u))-1)*avg Z (sample Z c (bump o (-log (1-u)) y) ts) := by
  have a : exp (-log (1-u))*(1-u) = 1 := by
    rw [exp_neg,exp_log (by linarith),inv_mul_cancel₀ (by linarith)]
  have b : exp (-log (1-u))*u = exp (-log (1-u))-1 := by linarith
  unfold sample avg
  rw [expect_cons,show spanTime (u::ts) = -log (1-u)+spanTime ts by rfl,exp_add]
  simp only [check_cons,Bool.false_eq_true,ite_false,ite_true]
  simp_rw [mul_add]
  rw [sum_add_distrib,← sum_mul,hz.2,one_mul,mul_add]
  congr 1
  · rw [mul_mul_mul_comm, a,one_mul]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show exp (-log (1-u)) * exp (spanTime ts) *
        (Z j * (u*expect Z ts (checkTime c (bump o (-log (1-u)) y) ts j))) =
        exp (-log (1-u))*u *
          (Z j * (exp (spanTime ts)*expect Z ts (checkTime c (bump o (-log (1-u)) y) ts j))) by ring,b]

theorem upto_nil (Z : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (o : Fin 3) (x : Fin 3 → ℝ) (m : ℕ) :
    upto Z f o x 0 m = f x := by
  rw [upto,sum_range_succ',layer_zero]
  have z (j : ℕ) : layer Z f o x 0 (j+1) = 0 := by
    apply sum_eq_zero
    intro s hs
    cases s with
    | nil => have := word_length hs; simp at this
    | cons i s => simp [vol]
  simp [z,show bump o 0 x=x by ext;simp [bump]]

theorem sample_nil (o : Fin 3) (c : Fin 3 → ℝ) (close : ∀ j, |x j-y j| ≤ 5) :
    test c x ≤ sample Z c y [] o := by
  simp only [sample,spanTime,List.map_nil,List.sum_nil,exp_zero,one_mul,expect_nil,
    checkTime,occupation_nil,add_zero]
  split
  · exact max_le (by norm_num) (min_le_left ..)
  next e =>
    push Not at e
    obtain ⟨j,h⟩ := e
    have big := abs_sub_le (y j) (x j) (c j)
    rw [abs_sub_comm (y j) (x j)] at big
    have one := single_le_sum (f:=fun i => |x i - c i|) (fun _ _ => abs_nonneg _) (mem_univ j)
    exact max_le le_rfl ((min_le_right ..).trans (by linarith [close j]))

end
end ThinMatmul.Border.Refresh.Poisson
