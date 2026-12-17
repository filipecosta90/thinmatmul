import GlobalBorderScale
import GlobalBorderWalk
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}


def Mass := ∀ {z : Fin 3 → ℝ} {ℓ r : ℕ}, Refresh.Valid z → 100 ≤ ℓ → r=2^(100*ℓ) →
  ∀ l : List ℕ, l.sum ≤ 2^ℓ → ℓ^2 ≤ l.sum →
  ∃ o ys, (ys : List (Fin 3)).length = l.sum*r ∧ (2:ℝ)^(-(20*(ℓ:ℝ))) ≤
    Refresh.goodMass z 4096 r ℓ l o ((Dyad.rates r l.sum).zip ys)

theorem Account.mass (h : Account z 4096 4096 ℓ s n d l)
    (law : Mass) (lg : 100 ≤ ℓ) :
    ∃ o ys, (ys : List (Fin 3)).length = l.sum*radix ℓ ∧ (2:ℝ)^(-(4096*(ℓ:ℝ))) ≤
      Refresh.goodMass z 4096 (radix ℓ) ℓ l o ((Dyad.rates (radix ℓ) l.sum).zip ys) := by
  have ge : ℓ^2 ≤ l.sum := by
    rw [h.lengths.cost]
    have a : 0 < stop 4096 := by decide
    exact (Nat.le_mul_of_pos_left _ a).trans h.enough
  obtain ⟨o,ys,nlen,w⟩ := law h.valid lg (r:=radix ℓ) rfl l
    (h.lengths.cost.le.trans ((Nat.le_add_left ..).trans h.time)) ge
  refine ⟨o,ys,nlen,le_trans ?_ w⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) ℓ])

def loss (c : ℕ) := 6*stop c+8*toll c+3
def cutoff (c : ℕ) := max (2^100) (stop c)

theorem initial_bound (hz : Refresh.Valid z) (big : 1≤ℓ) :
    let V := dots c ℓ 0 (reserve c ℓ) z
    ((V 0*V 1*V 2*balance x (reserve c ℓ):ℕ):ℝ) ≤
      2^((x:ℝ)+loss c*(ℓ:ℝ)^2) := by
  intro V
  let L : ℝ := wallet c ℓ + (reserve c ℓ:ℝ) + 1
  have fit (i) : (V i:ℝ) ≤ 2^L := by
    have q := high_side (exponent_nonneg (c:=c) (ℓ:=ℓ) (s:=0) (d:=reserve c ℓ) hz i)
    simpa only [dots,V,L,exponentAt,Nat.cast_zero,mul_zero,add_zero] using q
  simp only [Nat.cast_mul,balance,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (fit 0) (fit 1) (by positivity) (by positivity)) (fit 2)
      (by positivity) (by positivity)) (by positivity : 0≤(2:ℝ)^(x+reserve c ℓ))).trans ?_
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2),
    ←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  dsimp only [L,loss,wallet,reserve]
  push_cast
  have q : (1:ℝ) ≤ (ℓ:ℝ)^2 := by exact_mod_cast (show 1≤ℓ^2 from Nat.pow_pos big)
  linarith only [q]

theorem full (K : Type u) [Field K] (h : ∀ {ℓ z}, 100 ≤ ℓ → Play K 4096 4096 ℓ z) :
    Core K (loss 4096) (cutoff 4096) := by
  intro x hx z hz
  let ℓ := scale x
  have low : x < 2^ℓ := by
    have a := Nat.lt_log2_self (n:=x+2)
    unfold ℓ scale
    omega
  have high : 100≤ℓ := by
    have cap := (le_max_left _ _).trans hx
    by_contra! e
    exact low.not_ge ((Nat.pow_le_pow_right (by decide) e.le).trans cap)
  have cap : stop 4096 ≤ 2^ℓ := ((le_max_right _ _).trans hx).trans low.le
  have d := all (by norm_num : (4096:ℝ)≤(4096:ℕ)) (by norm_num) (by omega : 8 ≤ ℓ)
    cap hz (h high) x low
  exact ⟨_,(scalar_start K _ _).transfer d,initial_bound hz (by omega)⟩

end ThinMatmul.Border.Global
