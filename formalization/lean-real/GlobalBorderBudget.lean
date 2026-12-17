import GlobalBorderDot
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}

theorem span_formula (l : List ℕ) (i : Fin 3) :
    Dyad.span z C ℓ l i = C*(gain z i*l.sum+(ℓ:ℝ)*l.length)+3*l.length := by
  induction l with
  | nil => simp [Dyad.span]
  | cons j t ih =>
    change Dyad.quota z C ℓ j i+3+Dyad.span z C ℓ t i = _
    rw [ih,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    change C*(gain z i*j+ℓ)+3+_ = _
    ring

namespace Account
variable (h : Account z C c ℓ s n d l)
include h

theorem high (i : Fin 3) :
    logb 2 (dots c ℓ s d z i) + Dyad.span z C ℓ l i ≤ capacity ℓ := by
  obtain ⟨_,a,b,e,f⟩ := rates (cpos h.rate h.cover)
  let Z : ℕ := 2^ℓ
  have g : 8 ≤ Z := by have t := Nat.lt_two_pow_self (n:=ℓ); have := h.bits; unfold Z;omega
  have hn : n ≤ Z := (Nat.le_add_left ..).trans h.time
  have card : l.length ≤ Z := h.lengths.short.trans hn
  have lo := (gain_range h.valid i).1
  have u (j : ℕ) (p : j ≤ Z) : gain z i*j ≤ (Z:ℝ) :=
    (mul_le_of_le_one_left (by positivity) (gain_range h.valid i).2).trans (by exact_mod_cast p)
  have cost : C ≤ (Z:ℝ) :=
    h.cover.trans (by exact_mod_cast a.trans (b.trans (e.trans (f.trans h.steady))))
  have q : (ℓ:ℝ)*l.length ≤ (Z:ℝ)*Z := by
    exact_mod_cast Nat.mul_le_mul Nat.lt_two_pow_self.le card
  have p : C*(gain z i*n+(ℓ:ℝ)*l.length) ≤ (Z:ℝ)*(Z+(Z:ℝ)*Z) :=
    mul_le_mul cost (add_le_add (u n hn) q) (by positivity) (by positivity)
  have d1 : (d:ℝ) ≤ 2*Z := by
    have k := Nat.mul_le_mul_right (ℓ^2) f
    have big := h.enough
    have sm := h.finite
    rw [reserve,Nat.mul_assoc] at sm
    exact_mod_cast (show d ≤ 2*Z by omega)
  have d2 : (wallet c ℓ:ℝ) ≤ 2*Z := by
    exact_mod_cast (show wallet c ℓ ≤ 2*Z by rw [wallet,Nat.mul_assoc];exact Nat.mul_le_mul_left _ (h.enough.trans hn))
  have t := log_bound_up (exponent_nonneg (ℓ:=ℓ) (c:=c) (s:=s) (d:=d) h.valid i)
  rw [span_formula,h.lengths.cost]
  unfold dots exponentAt
  unfold exponentAt at t
  have hp : 8 ≤ (Z:ℝ) := by exact_mod_cast g
  have large : 16*(Z:ℝ)^3 ≤ (capacity ℓ:ℝ) := by
    have : capacity ℓ = Z^8 := by rw [capacity,Nat.mul_comm,pow_mul]
    rw [this,show ((Z^8:ℕ):ℝ)=(Z:ℝ)^8 by exact Nat.cast_pow _ _,show 8=5+3 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : (8:ℝ)^5 ≤ (Z:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hp _
    linarith
  have pa : 8*(Z:ℝ) ≤ (Z:ℝ)^2 := by nlinarith
  have pb : 8*(Z:ℝ)^2 ≤ (Z:ℝ)^3 := by nlinarith
  linarith only [hp,pa,pb,large,d1,d2,p,t,u s ((Nat.le_add_right ..).trans h.time),
    show (l.length:ℝ) ≤ Z by exact_mod_cast card]

theorem third (j : ℕ) (mem : j ∈ l) (i : Fin 3) :
    ask c ℓ z j i + 1 ≤ n/(8:ℝ) := by
  obtain ⟨a,_,e,_,_⟩ := rates (cpos h.rate h.cover)
  have f : (1024:ℝ)*speed c*(ℓ:ℝ)^2 ≤ n := by
    have m := (Nat.mul_le_mul_right (ℓ^2) (Nat.mul_le_mul_left 1024 e)).trans h.enough
    exact_mod_cast m
  have pos : 1 ≤ speed c*ℓ^2 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by have := h.bits;omega))
  have g : gain z i*n/(64*C) ≤ (n:ℝ)/64 := by
    have q := h.rate
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right ((gain_range h.valid i).2.trans q) (Nat.cast_nonneg (α:=ℝ) n)]
  linarith only [g,h.per i (h.lengths.cap j mem),f,
    show (1:ℝ) ≤ speed c*(ℓ:ℝ)^2 by exact_mod_cast pos]

theorem peak (j : ℕ) (mem : j ∈ l) :
    8*packet c ℓ z j 0*packet c ℓ z j 1*packet c ℓ z j 2 ≤ 2^(n/2) := by
  have tile (i) : (packet c ℓ z j i:ℝ) ≤ 2^((n:ℝ)/8) :=
    (high_side (ask_nonneg h.valid i)).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) (h.third j mem i))
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (tile 0) (by norm_num : (0:ℝ)≤8))
    (tile 1) (by positivity) (by positivity)) (tile 2) (by positivity) (by positivity)).trans ?_
  have r : (8:ℝ)=2^(3:ℝ) := by norm_num
  rw [r,←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2),
    ←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have v : 32 ≤ n := by
    have e := (rates (cpos h.rate h.cover))
    have y := h.enough
    have t := Nat.le_mul_of_pos_right (stop c) (show 0<ℓ^2 from Nat.pow_pos (show 0<ℓ by have := h.bits;omega))
    omega
  have : n+24 ≤ 4*(n/2) := by omega
  linarith only [show (n:ℝ)+24 ≤ 4*((n/2:ℕ):ℝ) by exact_mod_cast this,
    show 0 ≤ ((n/2:ℕ):ℝ) by positivity, show 3*(n:ℝ)+24 ≤ 8*((n/2:ℕ):ℝ) by exact_mod_cast (show 3*n+24 ≤ 8*(n/2) by omega)]

theorem paid : Dyad.Budget (radix ℓ) ℓ l z C (packet c ℓ z)
    (dots c ℓ s d z) (dots c ℓ (s+n) (d-price c ℓ l.length) z) (capacity ℓ) (2^(n/2)) :=
  ⟨radix_ge h.bits,h.rate,h.valid.1,fun _ => side_pos _,fun j _ i => h.width i j,
    h.size,h.entry,h.exit,h.peak,h.high⟩
end Account
end ThinMatmul.Border.Global
