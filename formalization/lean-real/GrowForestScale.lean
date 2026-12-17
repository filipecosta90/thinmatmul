import GrowTop
import GrowInductDef
import GrowScheduleSeed
import TossRootPass

/-! Choose all constants before the size and aspect ratio. Rounding
D times the logarithmic cube still leaves the required budget. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Tail.Toss.Root (factor)
variable {δ R A Z D x ρ : ℝ} {d : ℕ}

theorem scale_up (hd : 0<δ) (hu : δ≤1/4) (hr : 1≤R) :
    ∃ A Z D:ℝ, Flex.Scale δ (factor δ) (12*R) A Z D ∧
      Flex.EndScale δ A Z D (1510*R) ∧ 20000*R ≤ D := by
  have f := Tail.Toss.Root.factor_ge hd (le_refl δ) (by linarith)
  obtain ⟨A,Z,M,sc⟩ := Flex.scale hd hu (show 1 ≤ factor δ by linarith)
    (show 1 ≤ 12*R by linarith)
  obtain ⟨D,_,s,e⟩ := sc.extend (show 1 ≤ 1510*R by linarith)
  have dp : 0 ≤ D := by linarith only [s.mp]
  exact ⟨A,Z,D,s,e,by linarith only [s.bp,e.debit,mul_le_mul_of_nonneg_right hu dp,hr]⟩

theorem config_exists (sc : Flex.Scale δ (factor δ) (12*R) A Z D)
    (ends : Flex.EndScale δ A Z D (1510*R)) (high : 20000*R ≤ D) (hr : 1≤R) :
    ∀ᶠ x:ℝ in atTop, 1024 ≤ x ∧
      ∃ d:ℕ, (ell x:ℝ)^3 ≤ d ∧ Fine.pow (-(δ*d)) ≤ 1/x ∧
      ∀ ρ:ℝ, 2*δ ≤ ρ → ρ ≤ 1-2*δ → Config δ R A Z D x ρ d := by
  have dp : 1 ≤ D := by linarith
  have nd : 0 ≤ D := zero_le_one.trans dp
  filter_upwards [eventually_ge_atTop (1024:ℝ),eventually_ell 16,
    eventual_budget sc.dp (show 1 ≤ 16*(D+1) by linarith),
    seed_slack sc.dp (zero_lt_one : (0:ℝ)<1) 0] with x hx hl p slack
  let d := ⌈D*(ell x:ℝ)^3⌉₊
  have l : (1:ℝ) ≤ ell x := by linarith
  have le : (ell x:ℝ) ≤ (ell x:ℝ)^3 :=
    by simpa using pow_le_pow_right₀ l (show 1≤3 by decide)
  have big : D*(ell x:ℝ)^3 ≤ d := Nat.le_ceil _
  have enough := (le_mul_of_one_le_left (show 0 ≤ (ell x:ℝ)^3 by positivity) dp).trans big
  have cap : (d:ℝ) ≤ (D+1)*(ell x:ℝ)^3 := by
    rw [add_mul,one_mul]
    unfold d
    linarith only [hl,le,Nat.ceil_lt_add_one (show 0 ≤ D*(ell x:ℝ)^3 by positivity)]
  have px : 0 < x := by linarith
  have low : 16*(d:ℝ) ≤ x := by
    have g := (div_le_iff₀ (sqrt_pos_of_pos px)).mp p.2.2.2
    have sx : √x ≤ x := by nlinarith [sq_sqrt px.le]
    linarith only [g,sx,cap,px]
  refine ⟨hx,d,enough,?_,?_⟩
  · simpa only [zero_sub] using (slack d enough).2.2
  · intro ρ lo hi
    have dl : (12:ℝ) ≤ d := by linarith only [hl,le,enough]
    exact ⟨sc,ends,high,hr,lo,hi,by linarith,by exact_mod_cast hl,
      big,cap,low,by exact_mod_cast dl⟩

end ThinMatmul.Border.Grow
end
