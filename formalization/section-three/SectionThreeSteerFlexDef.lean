import Flex

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)

def deficit (y ρ Δ : ℝ) (w : ℕ) (V : Box) := lg (V 2) - Δ - ρ*(2*y-w)

def choose (δ y ρ Δ : ℝ) (w : ℕ) (V : Box) :=
  max δ (min (1-δ) ((2*ρ*y-lg (V 2)+Δ)/w))

end ThinMatmul.Border.Flex
end
