import BorderPrecision

/-! Exact finite loss inequalities. The copy discount has four factors.
For area, the two returned side dots cancel their own copy counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border
variable {s I : ℕ} {S : Series s} {w : List Bool} {V H L Z : Box} {ε δ : ℝ}

def bundleSize (H L : Box) : ℝ := volume (order H L)
def effective (H L : Box) : ℝ := (H 0:ℝ)*L 1*L 2

theorem bundle_pos (H L : Box) (h : ∀ i, 0 < H i) (l : ∀ i, 0 < L i) :
    0 < volume (order H L) := by
  have q (i) : 0 < order H L i := by unfold order;have := h i;have := l i;omega
  exact Nat.mul_pos (Nat.mul_pos (q 0) (q 1)) (q 2)

theorem bundle_rate (H L : Box) (h : ∀ i, 0 < H i) (l : ∀ i, 0 < L i) :
    effective H L ≤ bundleSize H L := by
  have lo (i) : H i ≤ order H L i := by unfold order;have := l i;omega
  have hi (i) : L i ≤ order H L i := by unfold order;have := h i;omega
  unfold effective bundleSize volume
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (lo 0) (hi 1)) (hi 2)

theorem into_bundles (pos : 0 < volume (order H L)) (cap : bundleSize H L ≤ ε*I) :
    (1-ε)*I ≤ bundleSize H L*(I/volume (order H L):ℕ) ∧
      bundleSize H L*(I/volume (order H L):ℕ) ≤ I :=
  ⟨floor_loss pos cap,by unfold bundleSize;exact_mod_cast Nat.mul_div_le I (volume (order H L))⟩

namespace Series
def beforeArea (S : Series s) (V : Box) (I : ℕ) : ℝ := (I:ℝ)*S.span [] * V 1 * V 2
def afterArea (S : Series s) (H L : Box) (I : ℕ) (w : List Bool) (Z : Box) : ℝ :=
  (S.share H L I w:ℝ)*S.span w*Z 1*Z 2

theorem positive_probability (S : Series s) (w : List Bool) : 0 ≤ S.prob w :=
  mul_nonneg (mul_nonneg (S.tree.unit 0 w).1 (S.tree.unit 1 w).1) (S.tree.unit 2 w).1

theorem Controlled.copies (h : S.Controlled V H w ε δ)
    (pos : 0 < volume (order H L)) (cap : bundleSize H L ≤ ε*I) :
    (1-ε)^4 * volume H * I * S.prob w ≤ bundleSize H L * S.share H L I w ∧
      bundleSize H L * S.share H L I w ≤ (1+ε)^3 * volume H * I * S.prob w := by
  obtain ⟨a,b⟩ := into_bundles pos cap
  have nn : 0 ≤ 1-ε := sub_nonneg.mpr h.small.le
  have r i := mul_nonneg nn (h.mass i).le
  have up i := mul_nonneg (show 0 ≤ 1+ε by linarith [h.loss]) (h.mass i).le
  have low := mul_le_mul (mul_le_mul (mul_le_mul (h.assigned 0).1
    (h.assigned 1).1 (r 1) (Nat.cast_nonneg _)) (h.assigned 2).1 (r 2)
    (by positivity)) a (mul_nonneg nn (Nat.cast_nonneg _)) (by positivity)
  have high := mul_le_mul (mul_le_mul (mul_le_mul (h.assigned 0).2
    (h.assigned 1).2 (Nat.cast_nonneg _) (up 0)) (h.assigned 2).2 (Nat.cast_nonneg _)
    (mul_nonneg (up 0) (up 1))) b (by unfold bundleSize;positivity)
    (mul_nonneg (mul_nonneg (up 0) (up 1)) (up 2))
  unfold volume at low high
  unfold share prob volume
  simp only [Nat.cast_mul]
  constructor
  · exact le_trans (le_of_eq (by ring)) (low.trans (le_of_eq (by ring)))
  · exact le_trans (le_of_eq (by ring)) (high.trans (le_of_eq (by ring)))

theorem Rounded.area (h : S.Rounded V H L w Z ε δ) (law : S.Prescribed)
    (pos : 0 < volume (order H L)) (cap : bundleSize H L ≤ ε*I) :
    (1-ε)^8 * effective H L * S.beforeArea V I * S.prob w ≤
      bundleSize H L * S.afterArea H L I w Z ∧
      bundleSize H L * S.afterArea H L I w Z ≤
        (1+ε) * effective H L * S.beforeArea V I * S.prob w := by
  obtain ⟨a,b⟩ := into_bundles pos cap
  have eq := S.cancellation law w h.live
  have nn : 0 ≤ 1-ε := sub_nonneg.mpr h.small.le
  have v i : 0 ≤ (L i:ℝ)*V i*S.growth i w :=
    mul_nonneg (by positivity) (((S.policy ℚ).ideal_pos i w).le)
  have u i := mul_nonneg (pow_nonneg nn 3) (v i)
  have t := mul_nonneg (show 0 ≤ 1+ε by linarith [h.loss]) (h.mass 0).le
  have low := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul (h.toControlled.assigned 0).1
      (h.dot 1).1 (u 1) (Nat.cast_nonneg _)) (h.dot 2).1 (u 2)
      (by positivity)) a (mul_nonneg nn (Nat.cast_nonneg _)) (by positivity))
    (Nat.cast_nonneg (S.span w))
  have high := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul (h.toControlled.assigned 0).2
      (h.dot 1).2 (by positivity) t) (h.dot 2).2 (by positivity)
      (mul_nonneg t (v 1))) b (by unfold bundleSize;positivity)
      (mul_nonneg (mul_nonneg t (v 1)) (v 2)))
    (Nat.cast_nonneg (S.span w))
  unfold volume at low high
  unfold beforeArea afterArea effective prob share volume
  simp only [Nat.cast_mul]
  constructor
  · refine le_trans (le_of_eq ?_) (low.trans (le_of_eq (by ring)))
    linear_combination -(1-ε)^8 * (H 0:ℝ) * L 1 * L 2 * I * V 1 * V 2 * S.tree.mass 0 w * eq
  · refine le_trans (le_of_eq (by ring)) (high.trans (le_of_eq ?_))
    linear_combination (1+ε) * (H 0:ℝ) * L 1 * L 2 * I * V 1 * V 2 * S.tree.mass 0 w * eq
end Series
end ThinMatmul.Border
