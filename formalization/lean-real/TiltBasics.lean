import ActualGains
import ZeroTilt

/-! The three retained scores in a run, in natural logarithms. The held leg
indexes the complementary side. In particular 1 means XZ and 2 means XY. -/

set_option autoImplicit false

namespace ThinMatmul.TiltGains
open RunClock ZeroTilt PackedHistory
open ThinMatmul.Dyadic (Pair)
open SingleRun (Trace)
open ActualGains (score pairs)
noncomputable section

variable {n M s : ℕ} {ρ : ℝ}

abbrev cfg (n M : ℕ) (z : Pair → Bool) : Config := ⟨n,M,z⟩

def axis (j : Fin 3) : Option Bool := if j = 0 then none else some (decide (j = 1))

def held (j : Fin 3) (p : Pair) (x y : List Batch) : ℝ :=
  ((heldCount j false x + heldCount j true y:ℕ):ℝ)*score p

def onTrace (j : Fin 3) (a : Trace s n M) : ℝ :=
  ((pairs n).map fun p => held j p (a.plan p false) (a.plan p true)).sum

def rate (ρ : ℝ) (n M : ℕ) (j : Fin 3) :=
  if j = 0 then (1+2*(M:ℝ)/n)*ρ*(1-ρ) else if j = 1 then 1-ρ else ρ

def Balanced (ρ : ℝ) (a : Trace s n M) : Prop :=
  ∀ j, |onTrace j a - rate ρ n M j * (n:ℝ) * s * Real.log 2| ≤
    2000*((s:ℝ)+n*Population.r n)

end
end ThinMatmul.TiltGains
