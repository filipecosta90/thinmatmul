import FullClock

/-! Keep the generating dimensions and their construction charge when
passing from a varying scale to a fixed-gap supplier. The program is
obtained by running the source on integers. No table is an input to
this algorithm. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {F : ℕ} {M : Machine}

structure Origin (M : Machine) (F : ℕ) where
  n : ℕ
  t : ℕ
  L : ℕ
  scales : Scales n t L F
  agrees : scales.clock = M

def Origin.produce (x : Origin M F) (a b K W R : ℕ) :=
  (x.scales.search a b K W R).1

theorem Origin.same (x : Origin M F) (a b K W R : ℕ) :
    x.produce a b K W R = (share M (a*b)).run a b K W R := by
  unfold Origin.produce
  rw [x.scales.correct, x.agrees, paid_eq, shared_run]

noncomputable def Origin.production (x : Origin M F) (N : ℕ) :=
  (x.scales.build N).total + x.scales.extra N

def Issued (M : Machine) (guard : Allows M.L M.J F) (x₀ : Origin M F)
    (k : ℕ) (ρ x H S E : ℝ) : Prop :=
  ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E) → vol x*H ≤ W → vol x*(1+H*S) ≤ R →
    let a := rows ρ x
    let b := cols ρ x
    ∃ p, x₀.produce a b K W R = some p ∧
      (paid M a b K W R).1 = some p ∧
      x₀.production (a*b) + totalCharge M guard a b K W R ≤ (a*b+2)^k

theorem Issued.covered {guard : Allows M.L M.J F} {x₀ : Origin M F}
    {k : ℕ} {ρ x H S E : ℝ} (h : Issued M guard x₀ k ρ x H S E) :
    Covered M guard k ρ x H S E := by
  intro K W R width budget count
  obtain ⟨p,hp,e,limit⟩ := h K W R width budget count
  exact ⟨p,(x₀.same ..).symm.trans hp,e,(Nat.le_add_left _ _).trans limit⟩

end ThinMatmul.Cascade.Compile.Guarded
