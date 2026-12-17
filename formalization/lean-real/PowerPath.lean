import PowerLeaves
import StraightAlgebraDebitSource

/-! The pruned expansion bound applies to the exact rational tests
and root addresses in the finite seed, for every fallback address. -/
namespace ThinMatmul.BudgetTransfer.Flat.Data
open WindowPower RationalStop.Integer StoppedList ShortListScale
variable {n q d t C m I x y k : ℕ} (a : Data I x y k m)

theorem live_paths (ok : a.Valid n d C) (p : WideList.Parameters n (Φ n) q t d)
    (fallback : Input (I^t) (x^t) (y^t)) :
    let D := a.powers n d t fallback
    (D.wires a.X.length).length ≤ a.r^t * 2^(PathCount.factor (C+C) C*q) ∧
    ((expanded D a.X.length).map Prod.snd).sum ≤
      a.X.length * (a.r^t * 2^(PathCount.factor (C+C) C*q)) := by
  intro D
  have go : ∀ i < a.X.length, ∀ z, D.plan.edges i z ≠ [] := by
    intro i hi z
    exact main_child a.X (stop a.bs t (ratio n d) n) hi z
  suffices h : (D.wires a.X.length).length ≤ a.r^t * 2^(PathCount.factor (C+C) C*q) from
    ⟨h,(leaf_calls D go).trans (Nat.mul_le_mul_left _ h)⟩
  change ((StoppedList.data a.layout a.X a.bs (a.wiringCode t fallback) n (ratio n d)).wires
    a.X.length).length ≤ _
  rw [← RationalStop.data_eq,ratio_eq]
  have np := p.positive.1
  have dp := p.positive.2.2
  have pos : 0 < Stage.rate n d := by unfold Stage.rate;positivity
  have gap : Stage.rate n d*(n:ℝ)*(n:ℝ) = d := by unfold Stage.rate;field_simp
  have poly : a.X.length*a.P ≤ n^(C+C) :=
    (Nat.mul_le_mul ok.steps ok.fan).trans_eq (pow_add ..).symm
  apply StoppedList.Data.count
  intro z
  exact (PathCount.short p a.X a.bands a.layout.slots (Stage.rate n d)
    pos gap ok.covers ok.last poly ok.weight z).1

end ThinMatmul.BudgetTransfer.Flat.Data
