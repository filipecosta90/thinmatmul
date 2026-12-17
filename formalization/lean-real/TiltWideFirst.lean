import TiltWideNetwork
import TiltWideBits

/-! First-leg costs and coefficient sizes in the positive-tilt list. -/

set_option autoImplicit false

namespace ThinMatmul.BudgetTransfer.Seed
open ShortListScale IntegralLayers IntegralAlgebra IntegralPlain SmoothOrders
open GroupedRect.Combine WindowPower
open BoundedBank (Allowed)
open Transpose
noncomputable section
variable {I x y k m n q t d C W M : ℕ}

private theorem overhead_bound {o D P h B H l : ℕ}
    (ho : o ≤ m) (hd : D ≤ 2^B) (hp : P ≤ 2^H) (hh : h ≤ 2^H) (fit : l ≤ o*D) :
    max m l ≤ m*2^B ∧
    m + o * Unpadded.overhead P h D ≤ 8*2^H*2^H * (m*2^B) := by
  have a : m ≤ m*2^B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  refine ⟨max_le a (fit.trans (Nat.mul_le_mul ho hd)),?_⟩
  have b : P+1 ≤ 2*2^H := by have := Nat.two_pow_pos H; omega
  have c : 1 ≤ 2^B*2^H*2^H := by exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have u : Unpadded.overhead P h D ≤ 1+2^B*(3*(2*2^H)*2^H) :=
    Nat.add_le_add_left (Nat.mul_le_mul hd (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) hh)) _
  refine (Nat.add_le_add_left (Nat.mul_le_mul ho u) m).trans ?_
  nlinarith only [Nat.mul_le_mul_left m c]

private theorem amplify {S H B A : ℕ} (ht : 0 < t)
    (low : max m S ≤ m*2^B)
    (cost : A ≤ 8*2^H*2^H * (m*2^B)) :
    m^t + 2*(t*A*(max m S)^(t-1)) ≤ m^t * 2^(5 + t + 2*H + B*t) := by
  have a : t*A*(max m S)^(t-1) ≤ t*(8*2^H*2^H)*(m*2^B)^t := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ cost) (Nat.pow_le_pow_left low _)).trans_eq ?_
    rw [← mul_assoc t, mul_assoc (_*_) _ _,← pow_succ',Nat.sub_add_cancel ht]
  have b : m^t ≤ (m*2^B)^t :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) _
  have u : 1 + 2*(t*(8*2^H*2^H)) ≤ 2^(5+t+2*H) := by
    have base := Nat.lt_two_pow_self (n:=t)
    have r := Nat.mul_le_mul_right (2^H*2^H) (show t+1 ≤ 2^t from base)
    rw [pow_add,pow_add,two_mul H,pow_add]
    norm_num
    nlinarith only [r,show 0 < 2^H*2^H by positivity]
  refine (Nat.add_le_add b (Nat.mul_le_mul_left 2 a)).trans ?_
  rw [← mul_assoc 2,← one_add_mul]
  refine (Nat.mul_le_mul_right _ u).trans_eq ?_
  rw [mul_pow,← pow_mul,pow_add _ _ (B*t)]
  ring

variable (a : Seed n d I x y k C m W (widePad n d M))

theorem base_cap (p : WideList.Parameters n (Φ n) q t d) :
    max (I*(x*y)) a.layout.slots.size ≤ I*(x*y)*2^(RunLoans.tiltBits n d M+2*Φ n) ∧
    a.preCost ≤ 8*2^(C*Φ n)*2^(C*Φ n) * (I*(x*y)*2^(RunLoans.tiltBits n d M+2*Φ n)) := by
  have sz : n^C ≤ 2^(C*Φ n) := by
    rw [Nat.mul_comm C, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans (Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by decide) p.large)) _
  have pad : a.D ≤ 2^(RunLoans.tiltBits n d M+2*Φ n) := by
    exact_mod_cast (show (a.D:ℝ) ≤ ((2^(RunLoans.tiltBits n d M+2*Φ n):ℕ):ℝ) from a.growth)
  exact overhead_bound a.fits pad (a.fan.trans sz) (a.steps.trans sz) a.pad

theorem wide_first (_hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (h : a.Small) (u v : ℕ) :
    ((a.layout.slots.size^t:ℕ):ℝ) ≤ area (I^t) (x^t) (y^t) * wideFactor n q M (wideAllowance C) ∧
    ∃ L : Network (E m) (Inputs u v (I^t) (x^t) (y^t))
        (Rows u v (I^t) (x^t) (y^t) (a.layout.slots.size^t)),
      First (a.wideList t) L ∧ Allowed (fun z => Height (orders m) z (2^(bitCap n C))) L.gates ∧
        (L.cost:ℝ) ≤ (u:ℝ)*v*area (I^t) (x^t) (y^t) * wideFactor n q M (wideAllowance C) := by
  have hp := p.positive.2.1
  have cap := a.base_cap p
  have r := wide_raw C hm pos p
  have e : a.layout.slots.size^t ≤ (I*(x*y))^t * 2^(wideBits C n d M t) := by
    have l := (Nat.le_max_right _ _).trans cap.1
    apply (Nat.pow_le_pow_left l t).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by unfold wideBits; omega))
  have val : (((I*(x*y))^t:ℕ):ℝ) = area (I^t) (x^t) (y^t) := by
    simp [area,mul_pow]
  have upper : ((((I*(x*y))^t * 2^(wideBits C n d M t):ℕ)):ℝ) ≤
      area (I^t) (x^t) (y^t) * wideFactor n q M (wideAllowance C) := by
    rw [Nat.cast_mul,val]
    exact mul_le_mul_of_nonneg_left r area_pos
  refine ⟨(Nat.cast_le.mpr e).trans upper,?_⟩
  obtain ⟨L,ok,clean,cost⟩ := a.first_raw (ok := fun z => Height (orders m) z (2^(bitCap n C)))
    h.X t hp u v
  refine ⟨L,ok,clean,?_⟩
  have eq : 2*(C*Φ n) = 2*C*Φ n := (mul_assoc ..).symm
  have b := amplify hp cap.1 cap.2
  rw [eq] at b
  have le : L.cost ≤ u*v * ((I*(x*y))^t * 2^(wideBits C n d M t)) :=
    cost.trans (Nat.mul_le_mul_left _ b)
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc ((u:ℝ)*v)]
  exact mul_le_mul_of_nonneg_left upper (by positivity)

end
end ThinMatmul.BudgetTransfer.Seed
