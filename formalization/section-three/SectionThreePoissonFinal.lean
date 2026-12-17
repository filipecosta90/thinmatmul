import SectionThreePoissonOccupy
import GlobalBorderAll

/-! Appendix C. Insert the matched-clock law into the gain and rank bounds. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Refresh.Poisson
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {r ℓ : ℕ} {x : ℝ}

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
    (occupy hz hl hr hn upper q time)
  exact ⟨o,ys,e,(x_cutoff hl hx).trans w⟩

theorem border_gains (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (groups : List ℕ) (upper : groups.sum≤2^ℓ) (hn : ℓ^2 ≤ groups.sum)
    (hx : (2:ℝ)^(ℓ-2) ≤ x) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=groups.sum*r ∧
      x^(-(20:ℝ)) ≤ goodMass z 4096 r ℓ groups o ((Dyad.rates r groups.sum).zip ys) := by
  have rp : 0 < r := by rw [hr];positivity
  have step : StepRange r (Dyad.rates r groups.sum) := fun _ h => Dyad.bounds h
  obtain ⟨o,ys,len,g⟩ := all_groups hz hl hr groups upper hn
    (Dyad.length _ _) step (Dyad.time rp _) hx
  exact ⟨o,ys,len.trans (Dyad.length ..),g⟩

theorem global_mass : Global.Mass := by
  intro z ℓ r hz hl hr groups upper hn
  have hx : (2:ℝ)^(ℓ-2) ≤ (2:ℝ)^(ℓ:ℝ) := by
    rw [rpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨o,ys,len,g⟩ := border_gains hz hl hr groups upper hn hx
  rw [←rpow_mul (by norm_num : (0:ℝ)≤2), show (ℓ:ℝ)*(-20) = -(20*ℓ) by ring] at g
  exact ⟨o,ys,len,g⟩

open Aspect
universe u

theorem all_shapes (K : Type u) [Field K] {A B C : ℕ}
    (pos : 0 < C) (bc : C ≤ B) (ab : B ≤ A) :
    let a := logb 2 A
    let b := logb 2 B
    let c := logb 2 C
    ∃ r : ℕ, Ranked r (multiplication K A B C) ∧
      (r:ℝ) ≤ 2^(exponent a b c + Global.absolute*(logb 2 (2+b))^2) :=
  Global.border_rank global_mass K pos bc ab

theorem square_bound (K : Type u) [Field K] (N : ℕ) (big : 2 ≤ N) :
    ∃ r : ℕ, Ranked r (multiplication K N N N) ∧
      (r:ℝ) ≤ (N:ℝ)^(9/4:ℝ) * 2^(Global.absolute*(logb 2 (2+logb 2 N))^2) :=
  Global.border_square global_mass K N big

end ThinMatmul.Border.Refresh.Poisson
end
