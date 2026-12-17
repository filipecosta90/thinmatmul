import UniformCover
import UniformSwitch

/-! With the gap fixed the branch is chosen only from the input
size. Both the comparison cost and the starting size are uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
variable {A B X U V R M ε x : ℝ} {C n d e f p r w L t : ℕ}
variable {T : Mesh.Tariff}


noncomputable def coeff (S R : ℝ) := max S R + 1
noncomputable def target (A B : ℝ) (n : ℕ) (q : ℝ) := Area A B n*q/logb 2 n

theorem packed_spend {q Z S : ℝ} {c : ℕ} (hn : 0<n) (hx : 2≤logb 2 n)
    (ab : A+B=2) (hq : 1≤q) (he : 0<ε) (sm : ε ≤ A*B/2)
    (hr : 0 ≤ R) (le : S ≤ R)
    (fee : (switchFee c n:ℝ) ≤ (n:ℝ)^2 / logb 2 n)
    (act : Z ≤ 2^(S*penalty ε)*target A B n q) :
    (switchFee c n:ℝ) + Z ≤ 2^((R+1)*penalty ε)*target A B n q := by
  obtain ⟨pay,pos,_⟩ := space hn hx ab hq fee
  exact (add_le_add le_rfl act).trans (spend he (top ab sm) hr le pos pay)

theorem plain_spend {Z S : ℝ} {c : ℕ} (hn : 0<n) (hx : 2≤logb 2 n)
    (ab : A+B=2) (he : 0<ε) (sm : ε ≤ A*B/2)
    (hr : 0 ≤ R) (le : S ≤ R)
    (fee : (switchFee c n:ℝ) ≤ (n:ℝ)^2 / logb 2 n)
    (act : Z ≤ 2^(S*penalty ε)*Area A B n) :
    (switchFee c n:ℝ) + Z ≤ 2^((R+1)*penalty ε)*Area A B n := by
  have pay := (space hn hx ab le_rfl fee).2.2
  exact (add_le_add le_rfl act).trans (spend he (top ab sm) hr le (by unfold Area;positivity) pay)

theorem log_ge : ∀ᶠ n : ℕ in atTop, 2 ≤ logb 2 n :=
  ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)

end ThinMatmul.WordRAM.Uniform
