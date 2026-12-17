import FullLedger

/-! The charged search accepts the same guard on exactly the same
program. The degree is independent of the varying scale. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1300000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
open IntegerScale (child child_eq)
variable {n i j N t L D : ℕ}

namespace Scales

variable (c : Scales n t L D)

def build (N : ℕ) : Pages n (child n) (child (child n)) t L N :=
  ⟨c.top.batch c.large (c.degree _ (by have := c.top.large; omega)) N,
   c.mid.batch c.large (c.degree _ (by have := c.mid.large; omega)) N,
   c.bot.batch c.large (c.degree _ (by have := c.bot.large; omega)) N⟩

theorem build_eq (N : ℕ) : (c.build N).source = c.material N := by
  simp only [Pages.source,build,Flat.Paid.batch_eq,material]

def run (a b K W R : ℕ) := Pages.perform a b K W R (c.build (a*b))

theorem run_eq (a b K W R : ℕ) :
    c.run a b K W R = ((c.generate a b K W R).1,(c.build (a*b)).total) := by
  rw [run,Pages.perform_eq,build_eq,generate,Material.goBits_eq]

theorem run_bound (L D : ℕ) :
    ∃ k : ℕ, ∀ {n t} (c : Scales n t L D) (N : ℕ), (c.build N).total ≤ (N+2)^k := by
  obtain ⟨k,h⟩ := Pages.ceiling (Flat.primeCost_poly L D)
  refine ⟨k,?_⟩
  intro n t c N
  exact h _ (c.top.batch_le _ _) (c.mid.batch_le _ _) (c.bot.batch_le _ _)

end Scales


theorem generated_search (ht : 2 ≤ t) (hl : 184921 ≤ L) :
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
                ∃ p fee, c.run a b K W R = (some p,fee) ∧ fee ≤ (a*b+2)^k := by
  obtain ⟨_,d,A,C,E,cp,ca,h⟩ := from_dimensions ht hl
  obtain ⟨k,bounded⟩ := Scales.run_bound L d
  refine ⟨k,d,A,C,E,cp,ca,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨c,ok⟩ := hn
  refine ⟨c,?_⟩
  intro ρ x lo hi big
  obtain ⟨high,exec⟩ := ok ρ x lo hi big
  dsimp only
  refine ⟨high,?_⟩
  intro K W R width work count
  obtain ⟨p,fee,e,_⟩ := exec K W R width work count
  exact ⟨p,_,(c.run_eq _ _ _ _ _).trans (by rw [e]),bounded c _⟩

end ThinMatmul.Cascade.Compile.Guarded
