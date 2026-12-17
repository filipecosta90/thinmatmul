import Mathlib.Analysis.SpecialFunctions.Log.Base
import TiltBinomial
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}

def fixed : List (ℝ × Fin 3) → (List Bool → ℝ) → ℝ
  | [], F => F []
  | (p,_)::l, F => (1-p)*fixed l (fun b => F (false::b)) +
      p*fixed l (fun b => F (true::b))

def score (i : Fin 3) : Fin 3 → List (ℝ × Fin 3) → List Bool → ℝ
  | x, (p,y)::l, b::w =>
    (if x ≠ y ∧ i ≠ x ∧ i ≠ y then (if b then 1 else 2)*(-logb 2 (1-p)) else 0) +
      score i (if b then y else x) l w
  | _, _, _ => 0

def exchanges (i : Fin 3) : Fin 3 → List (ℝ × Fin 3) → List Bool → ℝ
  | x, (_,y)::l, b::w =>
    (if x ≠ y ∧ i ≠ x ∧ i ≠ y ∧ b = true then 1 else 0) +
      exchanges i (if b then y else x) l w
  | _, _, _ => 0

def output : Fin 3 → List (ℝ × Fin 3) → List Bool → Fin 3
  | x, (_,y)::l, b::w => output (if b then y else x) l w
  | x, _, _ => x

end
end ThinMatmul.Border.Refresh
