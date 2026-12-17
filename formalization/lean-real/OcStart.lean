import BoundaryRate

/-! Occupation in the noninitial state. Clocks are measured in bits. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Real

def duration (t : ℝ) := Tail.time t / Real.log 2

def occupy : List ℝ → Bool → (ℝ → ℝ) → ℝ
  | [],_,F => F 0
  | t::ts,b,F =>
      let G := fun u => F ((if b then duration t else 0) + u)
      (1-t)*occupy ts b G + (t/2)*occupy ts false G + (t/2)*occupy ts true G

def fair : List ℝ → (ℝ → ℝ) → ℝ
  | [],F => F 0
  | w::ws,F => (fair ws F + fair ws (fun u => F (w+u)))/2

def heavy (ws : List ℝ) := (ws.filter (fun w => decide (1 ≤ w))).length

end ThinMatmul.Border.Occupancy
end
