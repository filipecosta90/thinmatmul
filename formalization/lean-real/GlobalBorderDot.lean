import GlobalBorderWidth
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}

namespace Account
variable (h : Account z C c ℓ s n d l)
include h


theorem per (i : Fin 3) (a : divisor c*ℓ*j ≤ divisor c*ℓ+t) :
    ask c ℓ z j i ≤ 2*speed c*(ℓ:ℝ)^2 + gain z i*t/(64*C) := by
  have rate := h.rate
  have cp := h.cover
  have cpos' : 0<C := by linarith
  have ⟨gp,gu⟩ := gain_range h.valid i
  have b : (64:ℝ)*speed c*c*ℓ*j ≤ 64*speed c*c*ℓ + (t:ℝ) := by
    unfold divisor at a
    exact_mod_cast a
  have mid : (64:ℝ)*speed c*C*ℓ*j ≤ 64*speed c*C*ℓ + (t:ℝ) := by
    by_cases jp : 1≤(j:ℝ)
    · have e := mul_nonneg (sub_nonneg.mpr cp) (sub_nonneg.mpr jp)
      linarith only [b,mul_nonneg (show 0≤(64:ℝ)*speed c*ℓ by positivity) e]
    · nlinarith only [mul_le_of_le_one_right
        (show 0≤(64:ℝ)*speed c*C*ℓ by positivity) (le_of_not_ge jp),
        Nat.cast_nonneg (α:=ℝ) t]
  have low : 1 ≤ (ℓ:ℝ) := by exact_mod_cast (show 1≤ℓ by have := h.bits; omega)
  have up := mul_le_mul_of_nonneg_left (gu.trans low)
    (show 0≤(64:ℝ)*speed c*C*ℓ by positivity)
  rw [ask,←sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < 64*C)]
  linarith only [up,mul_le_mul_of_nonneg_right mid gp]

theorem floor_room :
    4*speed c*(ℓ:ℝ)^2+2+C*ℓ+2*l.length ≤ (wallet c ℓ:ℝ) := by
  obtain ⟨_,l₁,l₂,_,_⟩ := rates (cpos h.rate h.cover)
  have pos : 1 ≤ divisor c := (cpos h.rate h.cover).trans (l₁.trans l₂)
  have a : 1 ≤ divisor c*ℓ^2 := Nat.mul_pos pos (Nat.pow_pos (by have := h.bits;omega))
  have cl : C*ℓ ≤ divisor c*(ℓ:ℝ)^2 :=
    mul_le_mul (h.cover.trans (by exact_mod_cast (l₁.trans l₂)))
      (by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) ℓ) (by positivity) (by positivity)
  have step : 4*speed c*(ℓ:ℝ)^2+2+divisor c*(ℓ:ℝ)^2+2*l.length ≤ (wallet c ℓ:ℝ) := by
    have v : speed c*ℓ^2 ≤ divisor c*ℓ^2 := Nat.mul_le_mul_right _ l₂
    have e : 4*speed c*ℓ^2+2+divisor c*ℓ^2+2*l.length ≤ wallet c ℓ := by
      simp only [wallet,stop,Nat.mul_assoc]
      have := h.calls
      omega
    exact_mod_cast e
  linarith only [step,cl]

theorem entry (p u : List ℕ) (j : ℕ) (e : l=p++j::u) (i : Fin 3) :
    (packet c ℓ z j i:ℝ)^2 ≤
      2^(logb 2 (dots c ℓ s d z i)+Refresh.targetGain z i*p.sum/C-C*ℓ-2*p.length) := by
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (high_side (ask_nonneg h.valid i)) 2).trans
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have a := h.per i (h.lengths.local_cap p u j e)
  rw [Nat.cast_add] at a
  have w := h.floor_room
  have v : (p.length:ℝ) ≤ l.length := by simp [e];positivity
  have gp := (gain_range h.valid i).1
  have rate := h.rate
  have g := log_bound (exponentAt c ℓ s d z i)
  unfold exponentAt at g
  have r : 2*(gain z i*((s:ℝ)+p.sum)/(64*C)) ≤ gain z i*s+gain z i*p.sum/C := by
    have q : 0<C := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right rate
      (show 0≤gain z i*s by positivity),show 0≤gain z i*s by positivity,
      show 0≤gain z i*p.sum by positivity]
  unfold dots exponentAt
  change _ ≤ _ + gain z i*p.sum/C - _ - _
  rw [Nat.cast_ofNat]
  linarith only [g,r,w,v,a,Nat.cast_nonneg (α:=ℝ) d]

theorem exit (i : Fin 3) :
    (dots c ℓ (s+n) (d-price c ℓ l.length) z i:ℝ) ≤
      2^(logb 2 (dots c ℓ s d z i)+Refresh.targetGain z i*l.sum-C-2*l.length) := by
  apply (high_side (exponent_nonneg h.valid i)).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [h.lengths.cost]
  have e := log_bound (exponentAt c ℓ s d z i)
  unfold dots exponentAt
  unfold exponentAt at e
  rw [Nat.cast_sub h.rich,price]
  change _ ≤ _ + gain z i*n - _ - _
  push_cast
  have low : 1 ≤ (ℓ:ℝ) := by exact_mod_cast (show 1≤ℓ by have := h.bits; omega)
  linarith only [e, h.cover,le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) c) low,
    Nat.cast_nonneg (α:=ℝ) l.length,low]

end Account
end ThinMatmul.Border.Global
