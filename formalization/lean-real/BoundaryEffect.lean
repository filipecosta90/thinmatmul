import BoundaryPair

/-! Evaluation against the ideal distribution. The two refreshes
act affinely on the distribution, independently of the reward. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
variable {l : List Move} {F G : Test}
variable {f x y t b m : ℝ}

open Gains (A B)
open RealScores (logarithm)
open TiltGains (law)
variable {ρ : ℝ} {s : Gains.State Bool ℝ}

def avg (f : ℝ) (s : Gains.State Bool ℝ) (F : Mark → ℝ) : ℝ :=
  F none + f*(s.v false*(F (some false)-F none) + s.v true*(F (some true)-F none))

def future (t f : ℝ) (j : Bool) (F : Mark → ℝ) (z : Mark) :=
  (1-t)*F z + (1-f)*t*F none + f*t*F (some j)

theorem advance (ρ : ℝ) (s : Gains.State Bool ℝ) (j : Bool) (F : Mark → ℝ) :
    avg f s (future t f j F) = avg f (Gains.next logarithm (law ρ) s t j) F := by
  cases j <;> simp [avg,future,Gains.next,Gains.update,Gains.bit] <;> ring

theorem conditional (j : Bool) (i z : Mark) (l : List Move)
    (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Range f) :
    mean f i (first t::last j t::l) z =
      ((1-A t f)*reward j t i z + A t f*reward j t i none) + future t f j (mean f i l) z := by
  have h : 0 < 1-f*t := by nlinarith [hf.2]
  simp only [mean,first,last,future,A,B]
  field_simp
  ring

end
end ThinMatmul.Border.Tail
