import FullWork
import PowerGuard

/-! Uniform readiness at three successive integer scales. All fields
of the scale certificate are propositions and erase at execution. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1300000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
open IntegerScale (child child_eq)
variable {n i j N t L D : ℕ}

structure Scales (n t L D : ℕ) : Prop where
  large : 184921 ≤ L
  degree : ∀ r : ℕ, 0 < r → Degree r L (catalogCost L (Flat.scaleCost L)) (D*r)
  top : Flat.Paid n t L
  mid : Flat.Paid (child n) t L
  bot : Flat.Paid (child (child n)) t L

theorem scales_ready (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, Scales n t L D := by
  obtain ⟨D,d⟩ := universal_degree L (catalogCost L (Flat.scaleCost L))
  obtain ⟨k,paid⟩ := Flat.prepare_paid hl ht
  have after : ∀ᶠ n : ℕ in atTop, Flat.Paid n t L :=
    (eventually_ge_atTop k).mono paid
  have h : Tendsto child atTop atTop :=
    grows.congr' ((eventually_ge_atTop 1).mono fun _ h => (child_eq h).symm)
  refine ⟨D,?_⟩
  filter_upwards [after,h.eventually after,(h.comp h).eventually after] with n a b c
  exact ⟨hl,d,a,b,c⟩

theorem Pages.ceiling {F : ℕ → ℕ} (hp : Poly F) :
    ∃ k, ∀ {n i j t L N} (p : Pages n i j t L N),
      (∀ x y z, (p.top.run x y z).2 ≤ F N) →
      (∀ x y z, (p.mid.run x y z).2 ≤ F N) →
      (∀ x y z, (p.bot.run x y z).2 ≤ F N) →
      p.total ≤ (N+2)^k := by
  have h := Flat.Batch.limit_poly hp
  obtain ⟨k,e⟩ := (h.add h).add h
  exact ⟨k,fun p a b c =>
    (Nat.add_le_add (Nat.add_le_add (p.top.cost_le a) (p.mid.cost_le b))
      (p.bot.cost_le c)).trans (e _)⟩

end ThinMatmul.Cascade.Compile.Guarded
