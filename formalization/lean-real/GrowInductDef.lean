import GrowTrace

/-! The remaining probability is the value of a state. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}
open Fine (left right goal grid leak)
open Rate (ell)
open Tail.Toss.Root (factor slope occupation)
open Occupancy (multi)
variable {T : ℝ}

def value (B T : ℝ) (s : ℕ) (ns : List ℕ) :=
  multi ns (fun u => if ((s:ℝ)+ns.sum)/2 + B ≤ T+u then 1 else 0)

def Induct : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 → ∃ R : ℝ, 1 ≤ R ∧
  ∀ {A Z D x ρ y U B : ℝ} {d s w i J : ℕ} {V : Box} {T : ℝ} (K : Type u) [Field K],
    Config δ R A Z D x ρ d → Line δ R A Z x ρ y d s w i J V T →
    (10*Z+4*(D+1)+2)*(ell x:ℝ)^3 + U ≤ Tail.Toss.κ ρ*B →
    Earn K V J (size (right ρ y)) (size (goal ρ y + U))
      (value B T s (plan d s w) - (4*((plan d s w).length:ℝ)+2)*(1/x))

end ThinMatmul.Border.Grow
