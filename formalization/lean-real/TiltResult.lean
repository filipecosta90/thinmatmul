import TiltComplete
import TiltFactoryPolicyCharge

/-! The three-parameter producer and its polynomial search tariff
are independent of the sides, requested width and accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m d r t a b K : ℕ}


def Engine.Reads (g : Engine t L) (deg : CoversSeeds L B) :=
  (∀ a b K, g.seedBuild deg a b K = (g.build a b K,total (seedCharge deg) g a b)) ∧
  (∀ n (hn : g.start ≤ n), let s := g.ready n hn
    (∀ i, s.base.plainReader s.large i = (s.base.point s.large i).packed) ∧
    (∀ i, s.middle.plainReader s.large i = (s.middle.point s.large i).packed) ∧
    (∀ i, s.bottom.plainReader s.large i = (s.bottom.point s.large i).packed))

theorem boundary_clock (ht : 2 ≤ t) :
    ∃ (g : Engine t 184921) (B k : ℕ) (deg : CoversSeeds 184921 B),
      g.Reads deg ∧ g.Boundary (g.fee deg policyCharge) k := by
  obtain ⟨g,B,k,deg,h⟩ := with_extra ht policyCharge
    (Controlled.joint policyCharge_controlled policyLimit_poly)
  refine ⟨g,B,k,deg,⟨g.seedBuild_eq deg,?_⟩,h⟩
  intro n hn s
  exact ⟨s.base.packed_reader s.large,s.middle.packed_reader s.large,
    s.bottom.packed_reader s.large⟩

end ThinMatmul.Cascade.Compile.Guarded.First
