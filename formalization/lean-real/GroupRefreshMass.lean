import GroupRefreshPartition
import GlobalBorderCore

/-! Instantiate the occupation law with the dyadic rates and with the
same groups used in the overall construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {r n ℓ : ℕ}

def OccupyLaw := ∀ {k m n : ℕ} {Z : Fin 3 → ℝ} {B : List (List ℝ)} {L ts : List ℝ},
    Valid Z → Ready ts → ts=B.flatten++L → spanTime ts=n*log 2 →
    2 ≤ k → 16*m ≤ k → B.length=k*m → spanTime L ≤ 3 →
    (∀ u∈B, 1/(k:ℝ) ≤ spanTime u ∧ spanTime u ≤ 1/(k:ℝ)+(1/(k:ℝ))^2) →
    1/2 ≤ (2*((m:ℝ)+1))^2 * (4*(k:ℝ)^3)^3 *
      (∑ o, Z o * expect Z ts (onTime Z n ts o))

theorem discretize (h : OccupyLaw) (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (hn : ℓ^2 ≤ n) (upper : n≤2^ℓ) (range : StepRange r ts) (time : spanTime ts=n*log 2) :
    (2:ℝ)^(-(16*(ℓ:ℝ))) ≤ ∑ o, z o * expect z ts (onTime z n ts o) := by
  let N := 2^ℓ
  let k := 16*N
  have rp : r=N^100 := by unfold N;rw [hr,← pow_mul,mul_comm]
  obtain ⟨m,B,L,_,mn,eq,len,tail,cells,small⟩ :=
    span_partition hl (N:=N) rfl (k:=k) rfl rp hn upper range time
  have kp : 2≤k := by
    have : 0<N := by unfold N;positivity
    unfold k
    omega
  have ready := range.ready (refresh_large hl hr upper).1
  have paid := h hz ready eq time kp (Nat.mul_le_mul_left 16 mn) len tail cells
  apply le_of_mul_le_mul_left _ (show 0 < (2*((m:ℝ)+1))^2 * (4*(k:ℝ)^3)^3 by positivity)
  refine le_trans ?_ paid
  rw [mul_comm _ ((2:ℝ)^(-(16*(ℓ:ℝ)))),← mul_assoc]
  exact small

theorem rate_mass_strong (h : OccupyLaw) (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (groups : List ℕ) (upper : groups.sum≤2^ℓ) (hn : ℓ^2 ≤ groups.sum) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=groups.sum*r ∧
      (2:ℝ)^(-(19*(ℓ:ℝ))) ≤ goodMass z 4096 r ℓ groups o ((Dyad.rates r groups.sum).zip ys) := by
  have rp : 0 < r := by rw [hr];positivity
  have step : StepRange r (Dyad.rates r groups.sum) := fun _ h => Dyad.bounds h
  have time : spanTime (Dyad.rates r groups.sum) = groups.sum*log 2 := Dyad.time rp _
  obtain ⟨o,ys,len,g⟩ := from_occupation hz hl hr groups upper (Dyad.length _ _) step
    (discretize h hz hl hr hn upper step time)
  exact ⟨o,ys,len.trans (Dyad.length ..),g⟩

theorem rate_mass (h : OccupyLaw) : Global.Mass := by
  intro z ℓ r hz hl hr groups upper hn
  obtain ⟨o,ys,len,g⟩ := rate_mass_strong h hz hl hr groups upper hn
  refine ⟨o,ys,len,le_trans ?_ g⟩
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) ℓ])

end ThinMatmul.Border.Refresh
