import FullRequest
import WindowJobs

/-! From scale indices to the guarded algebra program. The procedure
receives no circuit, coefficient table, layout, or choice of reader. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1300000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
open IntegerScale (child child_eq)
variable {n i j N t L D : ℕ}


def Scales.material (c : Scales n t L D) (N : ℕ) :
    Material n (child n) (child (child n)) t L N :=
  ⟨c.top.archive c.large N,c.mid.archive c.large N,c.bot.archive c.large N⟩

def Scales.generate (c : Scales n t L D) (a b K W R : ℕ) :=
  (c.material (a*b)).goBits a b K W R

/-- The counter here charges the order sweep. The following accounting
also includes the routing and local records. -/
theorem from_dimensions (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∃ k d : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L (Flat.scaleCost L) + 2 ∧
      ∀ᶠ n : ℕ in atTop, ∃ c : Scales n t L d,
        ∀ ρ x : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          let H := factor (A+42) (Φ n)
          let a := rows ρ x
          let b := cols ρ x
          (q:ℝ) ≤ x/n ∧ ∀ K W R : ℕ,
              (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) → vol x*H ≤ W →
              vol x*(1+H*savingFactor n q) ≤ R →
                ∃ p fee, c.generate a b K W R = (some p,fee) ∧ fee ≤ (a*b+2)^k := by
  obtain ⟨d,ready⟩ := scales_ready ht hl
  obtain ⟨k,A,C,E,cp,ca,h⟩ := seeded_bits ht hl
  refine ⟨k,d,A,C,E,cp,ca,?_⟩
  filter_upwards [ready,h] with n c step
  exact ⟨c,fun ρ x lo hi big => step.2 ρ x lo hi big (c.material _)⟩

end ThinMatmul.Cascade.Compile.Guarded
