import FlexFront

/-! One adaptive root step. The same scale works for all surviving
histories and no choice of the ambient field enters the estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}
open Tail.Toss.Root (occupation Pass slope)

theorem Good.step {a : Tail.Jobs} {b : List Bool}
    (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L)
    (length : Tail.Toss.length (a.map Prod.fst) = n d s w)
    (pass : Pass (n d s w) (σ ρ d s w V) (slope δ) C L a b)
    (drift : ∀ j : Tail.Mark, |lg (W (Global.rewardLeg j))-lg (V (Global.rewardLeg j))-
      Tail.bits a b j| ≤ K*L^2) :
    Good δ ρ L A B d (s+n d s w) (w-n d s w) (i+1) W (T+occupation a b) := by
  have x : |lg (W 0)-lg (V 0)-Tail.bits a b none| ≤ K*L^2 := drift none
  have y : |lg (W 1)-lg (V 1)-Tail.bits a b (some true)| ≤ K*L^2 := drift (some true)
  have u : |lg (W 2)-lg (V 2)-Tail.bits a b (some false)| ≤ K*L^2 := drift (some false)
  refine ⟨h.next_balance sc big wl l (le_trans (le_add_of_nonneg_right (abs_nonneg _))
    pass.near) u,h.next_area sc pass.sum y u,
    h.next_width sc lo hi big wl l pass.near pass.corrected x u,?_⟩
  have gain := sc.gain (s:=s) big wl l
  have ok (j : Tail.Mark) : c δ*((d:ℝ)+(↑(s+n d s w):ℝ)) ≤ lg (W (Global.rewardLeg j)) := by
    have bound := pass.prefix a [] rfl j
    rw [length] at bound
    rw [Nat.cast_add]
    linarith only [gain,bound,(abs_le.mp (drift j)).1,h.lower (Global.rewardLeg j)]
  intro j
  fin_cases j
  · exact ok none
  · exact ok (some true)
  · exact ok (some false)

end ThinMatmul.Border.Flex
