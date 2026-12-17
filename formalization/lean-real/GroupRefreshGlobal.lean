import GroupRefreshMass
import GroupRefreshMatched
import RefreshTotal

/-! Simultaneous concentration with all fixed-schedule requirements,
in both the discretized and physical parameterizations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {r ℓ : ℕ} {x : ℝ}

theorem occupy : OccupyLaw := by
  intro k m n Z B L ts hz ht eq time hk cap len tail cells
  subst ts
  exact by_codes hz ht hk cap len cells
    (fun _ _ _ _ hw hs sx hl code => matched hz ht time hk cap len tail cells hw hs sx hl code)

theorem global_mass : Global.Mass := rate_mass occupy

theorem x_cutoff (hl : 100≤ℓ) (hx : (2:ℝ)^(ℓ-2) ≤ x) :
    x^(-(20:ℝ)) ≤ (2:ℝ)^(-(19*(ℓ:ℝ))) := by
  have p : 0<x := lt_of_lt_of_le (by positivity) hx
  have room : 19*(ℓ:ℝ) ≤ ((ℓ-2:ℕ):ℝ)*20 := by
    rw [Nat.cast_sub (by omega : 2≤ℓ)]
    push_cast
    linarith [show (100:ℝ)≤ℓ by exact_mod_cast hl]
  rw [rpow_neg p.le,rpow_neg (by norm_num : (0:ℝ)≤2)]
  rw [← one_div,← one_div]
  refine one_div_le_one_div_of_le (by positivity)
    ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) room).trans ?_)
  · rw [rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]
    exact rpow_le_rpow (by positivity) hx (by norm_num)

theorem all_groups (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (groups : List ℕ) (upper : groups.sum≤2^ℓ) (hn : ℓ^2 ≤ groups.sum)
    (len : ts.length=groups.sum*r) (q : StepRange r ts)
    (time : spanTime ts=groups.sum*log 2) (hx : (2:ℝ)^(ℓ-2) ≤ x) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=ts.length ∧
      x^(-(20:ℝ)) ≤ goodMass z 4096 r ℓ groups o (ts.zip ys) := by
  obtain ⟨o,ys,e,w⟩ := from_occupation hz hl hr groups upper len q
    (discretize occupy hz hl hr hn upper q time)
  exact ⟨o,ys,e,(x_cutoff hl hx).trans w⟩

theorem border_gains (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (groups : List ℕ) (upper : groups.sum≤2^ℓ) (hn : ℓ^2 ≤ groups.sum)
    (hx : (2:ℝ)^(ℓ-2) ≤ x) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=groups.sum*r ∧
      x^(-(20:ℝ)) ≤ goodMass z 4096 r ℓ groups o ((Dyad.rates r groups.sum).zip ys) := by
  obtain ⟨o,ys,e,w⟩ := rate_mass_strong occupy hz hl hr groups upper hn
  exact ⟨o,ys,e,(x_cutoff hl hx).trans w⟩

end ThinMatmul.Border.Refresh
