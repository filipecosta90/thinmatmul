import MeshClock
/-! The power, the shape compiler and the timing constant are
independent of β throughout a compact interval above the threshold. -/
set_option exponentiation.threshold 1024
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

open Filter Real
variable {β H : ℝ}

theorem standardize (lo : 1/2 ≤ β) (hi : β ≤ H) :
    ∃ s : Size, [1,1,β].Perm [s.a,s.b,s.c] ∧ s.a+s.b ≤ H+2 ∧
      s.x = 1+β+1/(4*β) := by
  have p : 0 < β := by linarith
  have h : Shape.omega 1 1 β = 1+β+1/(4*β) := by
    rw [Shape.omega_columns p]
    split
    · rw [show β=1/2 by linarith]
      norm_num
    · rfl
  rcases le_total β 1 with e|e
  · refine ⟨⟨1,1,β,p.le,e,le_rfl⟩,List.Perm.refl _,?_,?_⟩
    · change 1+1 ≤ H+2;linarith
    · change exponent 1 1 β = _
      rwa [exponent,ite_eq_right p.ne']
  · refine ⟨⟨β,1,1,zero_le_one,le_rfl,e⟩,?_,?_,?_⟩
    · exact (List.Perm.cons 1 (.swap _ _ [])).trans (.swap _ _ _)
    · change β+1 ≤ H+2;linarith
    · change exponent β 1 1 = _
      rw [exponent,ite_eq_right one_ne_zero,Shape.omega_cycle p zero_lt_one zero_lt_one]
      exact h

theorem columns (P : ParserCharge) (T : Tariff) (hh : 1/2 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x : ℝ in atTop, ∀ β : ℝ, 1/2 ≤ β → β ≤ H →
      Paid P T 1 1 β x (1+β+1/(4*β)+M*(logb 2 x/x)^(2/5:ℝ)) := by
  obtain ⟨L,l,h⟩ := time P T (show 1 ≤ H+2 by linarith)
  refine ⟨L,l,?_⟩
  filter_upwards [h] with x hx
  intro β lo hi
  obtain ⟨s,o,p,q⟩ := standardize lo hi
  rw [←q]
  exact hx s p _ _ _ o

end ThinMatmul.Aspect.Mesh
