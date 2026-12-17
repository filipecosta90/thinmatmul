import GlobalBorderBudget
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}

def balance (w d : ℕ) := 2^(w+d)
def transfer (c ℓ q w d : ℕ) := balance w (d-price c ℓ q) * 2^(4*q + c*ℓ + 1)

theorem rebate (q x : ℕ) (hc : C ≤ c) :
    (x:ℝ) + x ≤ gamma^q * (↑(x*2^(4*q+c*ℓ+1):ℕ):ℝ) * 2^(-(C*ℓ)) := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_add, pow_mul]
  have pay : (1:ℝ) ≤ 2^(c*ℓ) * 2^(-(C*ℓ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_mul]
    apply Real.one_le_rpow (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) ℓ)]
  have eq : gamma^q * ((2:ℝ)^4)^q = 1 := by rw [← mul_pow];norm_num [gamma]
  calc (x:ℝ) + x ≤ (x+x:ℝ) * (2^(c*ℓ) * 2^(-(C*ℓ))) :=
         le_mul_of_one_le_right (by positivity) pay
       _ = gamma^q * ((2:ℝ)^4)^q * ((x+x:ℝ) * (2^(c*ℓ) * 2^(-(C*ℓ)))) := by rw [eq,one_mul]
       _ = _ := by ring

namespace Account
variable (h : Account z C c ℓ s n d l)
include h

theorem bank (w : ℕ) :
    radix ℓ * 2^l.sum * transfer c ℓ l.length w d ≤ balance (w+n) d := by
  unfold transfer balance radix
  rw [h.lengths.cost,←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e := h.rich
  unfold price at e ⊢
  rw [Nat.add_mul] at e ⊢
  omega

theorem debt : l.length*March.cells (capacity ℓ)*2^(n/2) ≤ 2^n := by
  have cap : March.cells (capacity ℓ) ≤ 2^(2+(8*ℓ+1)*3) := by
    have hp : 0<2^(8*ℓ) := Nat.two_pow_pos _
    rw [March.cells,capacity,pow_add 2 2,pow_mul 2 (8*ℓ+1)]
    apply Nat.mul_le_mul (by decide)
    apply Nat.pow_le_pow_left
    rw [pow_succ]
    omega
  have size : 64*ℓ ≤ n := by
    have cp := rates (cpos h.rate h.cover)
    have hs : 64 ≤ stop c := by omega
    exact (Nat.mul_le_mul hs (Nat.le_self_pow (by decide : 2≠0) ℓ)).trans h.enough
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (h.lengths.short.trans ((Nat.le_add_left ..).trans h.time)) cap)) ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.bits; omega)

theorem pay {w : ℕ} (hw : n≤w) :
    (balance w (d-price c ℓ l.length):ℝ)+l.length*March.cells (capacity ℓ)*(↑(2^(n/2):ℕ):ℝ) ≤
    gamma^l.length*transfer c ℓ l.length w d*(2:ℝ)^(-(C*ℓ)) := by
  have step : l.length*March.cells (capacity ℓ)*2^(n/2) ≤ balance w (d-price c ℓ l.length) :=
    h.debt.trans (Nat.pow_le_pow_right (by decide) (hw.trans (Nat.le_add_right ..)))
  refine le_trans ?_ (rebate l.length _ h.cover)
  exact add_le_add_right (by exact_mod_cast step) _
end Account
end ThinMatmul.Border.Global
