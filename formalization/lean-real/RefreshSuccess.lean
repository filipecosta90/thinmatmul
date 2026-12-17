import RefreshLaw
import GroupRefresh
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}

def targetGain (z : Fin 3 → ℝ) (i : Fin 3) := 4*z (i+1)*z (i+2)

structure Success (z : Fin 3 → ℝ) (C : ℝ) (r ℓ : ℕ) (groups : List ℕ)
    (o : Fin 3) (l : List (ℝ × Fin 3)) (w : List Bool) : Prop where
  last : ∀ i, |score i o l w - targetGain z i*groups.sum| ≤ C
  initial : ∀ (s t : List ℕ), groups = s++t → ∀ i,
    targetGain z i*s.sum/C-C*ℓ ≤ score i o (l.take (s.sum*r)) (w.take (s.sum*r))
  block : ∀ (s t : List ℕ) (j : ℕ), groups = s++j::t → ∀ i,
    let x := output o (l.take (s.sum*r)) (w.take (s.sum*r))
    let a := (l.drop (s.sum*r)).take (j*r)
    let b := (w.drop (s.sum*r)).take (j*r)
    score i x a b ≤ C*(targetGain z i*j+ℓ) ∧
      exchanges i x a b ≤ C*(targetGain z i*j+ℓ)

open scoped Classical in
def goodMass (z : Fin 3 → ℝ) (C : ℝ) (r ℓ : ℕ) (groups : List ℕ)
    (o : Fin 3) (l : List (ℝ × Fin 3)) :=
  fixed l (fun w => if Success z C r ℓ groups o l w then 1 else 0)

end
end ThinMatmul.Border.Refresh
