import GroupRefreshClock

/-! Simultaneous conversion of the three occupation estimates. In
particular, no concentration estimate is conditioned on a rare event. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {r n ℓ : ℕ}

theorem mark_le (hz : Valid z) (i : Fin 3) : z i ≤ 1 :=
  (Finset.single_le_sum (f:=z) (fun j _ => hz.1 j) (Finset.mem_univ i)).trans_eq hz.2

theorem close_prediction (hz : Valid z) {o : Fin 3} {w : Path}
    (h : ∀ i, |occupation i ts o w - ((n:ℝ)*log 2)*z i| ≤ 30) (i : Fin 3) :
    |idealGain z i ts o w - targetGain z i*n| ≤ 240 := by
  let δ (k : Fin 3) := occupation k ts o w - ((n:ℝ)*log 2)*z k
  have small (j k : Fin 3) : |z j*δ k| ≤ 30 := by
    rw [abs_mul,abs_of_nonneg (hz.1 j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mark_le hz j)).trans (h k)
  have lp : 0<log 2 := by linarith [log_two_window.1]
  have eq : idealGain z i ts o w-targetGain z i*n =
      (2/log 2)*(z (i+1)*δ (i+2) + z (i+2)*δ (i+1)) := by
    unfold idealGain targetGain δ
    field_simp
    ring
  rw [eq,abs_mul,abs_of_nonneg (show 0≤2/log 2 by positivity)]
  have cap : 2/log 2 ≤ 4 := (div_le_iff₀ lp).mpr (by linarith [log_two_window.1])
  refine (mul_le_mul cap ((abs_add_le ..).trans (add_le_add (small _ _) (small _ _)))
    (abs_nonneg _) (by norm_num)).trans ?_
  norm_num

theorem refresh_large (hl : 100 ≤ ℓ) (hr : r = 2^(100*ℓ)) (hn : n≤2^ℓ) :
    2≤r ∧ n≤r := by
  rw [hr]
  exact ⟨Nat.le_self_pow (by omega) _,hn.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def Quiet (z : Fin 3 → ℝ) (ts : List ℝ) (o : Fin 3) (w : Path) : Prop :=
  ∀ i, ¬1 < |fluctuation z i ts o w|

theorem timed_prediction (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (hn : n≤2^ℓ) (len : ts.length=n*r) (q : StepRange r ts) (o : Fin 3) (w : Path)
    (h : ∀ i, |occupation i ts o w - ((n:ℝ)*log 2)*z i| ≤ 30)
    (quiet : Quiet z ts o w) :
    ∀ i, |rewards i ts o w - targetGain z i*n| ≤ 4096 := by
  intro i
  obtain ⟨e,u⟩ := refresh_large hl hr hn
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have b : (ts.length:ℝ)*(4*(1/(r:ℝ))^2) ≤ 4 := by
    rw [len]
    push_cast
    field_simp
    linarith [show (n:ℝ)≤r by exact_mod_cast u]
  have x := abs_le.mp ((bias hz e q i o w).trans b)
  have y := abs_le.mp (close_prediction hz h i)
  have t := abs_le.mp (le_of_not_gt (quiet i))
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2,t.1,t.2]

theorem loss_number (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (hn : n≤2^ℓ) (len : ts.length=n*r) :
    3*((ts.length:ℝ)*(8*(1/(r:ℝ)))^2) ≤ (2:ℝ)^(-(17*(ℓ:ℝ))) := by
  have rp : 0<(r:ℝ) := by rw [hr];positivity
  have eq : 3*((ts.length:ℝ)*(8*(1/(r:ℝ)))^2) = 192*n/(r:ℝ) := by
    rw [len]
    push_cast
    field_simp
    ring
  rw [eq,rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have a : (2:ℝ)^(17*(ℓ:ℝ)) = (2:ℝ)^(17*ℓ) := by
    rw [← rpow_natCast];push_cast;rfl
  rw [a,← one_div,div_le_div_iff₀ rp (by positivity),one_mul]
  have b : 192*n*2^(17*ℓ) ≤ r := by
    rw [hr]
    calc
      _ ≤ 2^8*2^ℓ*2^(17*ℓ) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hn)
      _ ≤ _ := by rw [← pow_add,← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast b

theorem quiet_failure (hz : Valid z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (hn : n≤2^ℓ) (len : ts.length=n*r) (q : StepRange r ts) (o : Fin 3) :
    expect z ts (fun w => flag (¬Quiet z ts o w)) ≤ (2:ℝ)^(-(17*(ℓ:ℝ))) := by
  have e := (refresh_large hl hr hn).1
  have h := union_failure (B:=ts.length*(8*(1/(r:ℝ)))^2) hz (q.ready e) (fun i w => ¬1 < |fluctuation z i ts o w|)
    (fun i => by simpa only [not_not] using fluctuation_failure hz e q i o)
  rw [Fintype.card_fin] at h
  exact h.trans (by simpa using loss_number hl hr hn len)

end ThinMatmul.Border.Refresh
