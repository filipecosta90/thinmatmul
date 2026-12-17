import BorderCoarse

/-! At most one bundle is lost per entering key. A single discount
of 1/16 covers all axes together, independently of the group size. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border
variable {s : ℕ} {S : Series s} {V H : Box} {w : List Bool}

def gamma : ℝ := 1/16
theorem gamma_range : 0 < gamma ∧ gamma ≤ 1 := by norm_num [gamma]

def expense (H : Box) := volume (order H H)
theorem expense_bound (H : Box) : expense H ≤ 8 * volume H := by
  have e (i) : order H H i ≤ 2*H i := by unfold order;omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (e 0) (e 1)) (e 2)).trans_eq (by unfold volume;ring)

theorem quotient_cost (n P : ℕ) (p : 0 < P) :
    (n:ℝ)-P ≤ (P:ℝ)*(n/P:ℕ) := by
  rw [sub_le_iff_le_add]
  have e : n ≤ P*(n/P)+P := by
    have h := Nat.div_add_mod n P
    have t := Nat.mod_lt n p
    omega
  exact_mod_cast e

namespace Series.Axes
variable (a : S.Axes H w) (fund : Series.Funded H V)
include a fund

theorem per_bundle :
    gamma*(expense H:ℝ)*S.prob w ≤ volume (S.tree.count H w) := by
  have k := a.safe fund
  have r i := mul_nonneg (sub_nonneg.mpr k.small.le) (k.mass i).le
  have asg i := (k.assigned i).1
  have low := mul_le_mul (mul_le_mul (asg 0) (asg 1) (r 1) (Nat.cast_nonneg _))
    (asg 2) (r 2) (by positivity)
  have part : 1/2*(volume H:ℝ)*S.prob w ≤ volume (S.tree.count H w) := by
    have e : 1/2*(volume H:ℝ)*S.prob w ≤ (1-1/8)^3*(volume H:ℝ)*S.prob w :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
        (S.positive_probability w)
    refine e.trans ?_
    unfold volume prob
    simp only [Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) low
  refine le_trans ?_ part
  apply mul_le_mul_of_nonneg_right _ (S.positive_probability _)
  have x : (expense H:ℝ) ≤ 8*(volume H:ℝ) := by exact_mod_cast expense_bound H
  unfold gamma
  linarith

theorem send (n : ℕ) :
    gamma*((n:ℝ)-expense H)*S.prob w ≤ S.share H H n w := by
  have e : 0 < expense H := bundle_pos H H a.pos a.pos
  have l := mul_le_mul_of_nonneg_left (quotient_cost n (expense H) e)
    (mul_nonneg gamma_range.1.le (S.positive_probability w))
  have u := mul_le_mul_of_nonneg_right (a.per_bundle fund)
    (Nat.cast_nonneg (α:=ℝ) (n/expense H))
  rw [Series.share,Nat.cast_mul]
  change _ ≤ (volume (S.tree.count H w):ℝ)*(n/expense H:ℕ)
  linarith only [l,u]

end Series.Axes
end ThinMatmul.Border
