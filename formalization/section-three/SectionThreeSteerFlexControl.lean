import SectionThreeSteerFlexDef

/-! The intended terminal proportion stays inside the clipping interval.
We bound its linear and quadratic errors on the next half-size step. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ Δ Δ' y L A B M C K T : ℝ} {d s w : ℕ} {V W : Box}

theorem steer_control
    (h : |deficit y ρ Δ w V| ≤ A*√(L*w))
    (sc : Scale δ C K A B M) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) (half : n d s w = w/2) :
    choose δ y ρ Δ w V = (2*ρ*y-lg (V 2)+Δ)/w ∧
    |choose δ y ρ Δ w V-ρ| * (n d s w:ℝ) ≤ 2*A*√((n d s w:ℝ)*L) ∧
    δ ≤ choose δ y ρ Δ w V ∧ choose δ y ρ Δ w V ≤ 1-δ := by
  let u := (2*ρ*y-lg (V 2)+Δ)/w
  have hn : 3 ≤ n d s w := (sc.room big wl l).1
  have np : 0 < (n d s w:ℝ) := Nat.cast_pos.mpr (by omega)
  have wp : 0 < (w:ℝ) := Nat.cast_pos.mpr (by omega)
  have eq : (u-ρ)*(w:ℝ) = -deficit y ρ Δ w V := by
    unfold u deficit
    field_simp
    ring
  have same := congrArg (fun x : ℝ => |x|) eq
  rw [abs_mul,abs_of_pos wp,abs_neg] at same
  have mn : (w:ℝ) ≤ 4*(n d s w:ℝ) := by
    exact_mod_cast (show w ≤ 4*n d s w by omega)
  have lp := zero_lt_one.trans_le l
  have cap : √(L*w) ≤ 2*√((n d s w:ℝ)*L) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right mn lp.le]
  have control : |u-ρ| *(n d s w:ℝ) ≤ 2*A*√((n d s w:ℝ)*L) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show n d s w ≤ w by omega)) (abs_nonneg _)) ?_
    rw [same]
    exact h.trans ((mul_le_mul_of_nonneg_left cap (zero_le_one.trans sc.ap)).trans_eq (by ring))
  have dp := sc.dp
  have le : |u-ρ| ≤ δ := by
    apply le_of_mul_le_mul_right (control.trans ?_) np
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (sc.absorb (s:=s) big wl l).2.1 np.le]
  have sides : δ≤u ∧ u≤1-δ := by
    constructor <;> linarith only [lo,hi,(abs_le.mp le).1,(abs_le.mp le).2]
  have e : choose δ y ρ Δ w V = u := by
    unfold choose
    rw [min_eq_right sides.2,max_eq_right sides.1]
  rw [e]
  exact ⟨rfl,control,sides⟩

theorem steer_target
    (h : |deficit y ρ Δ w V| ≤ A*√(L*w))
    (sc : Scale δ C K A B M) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) (half : n d s w = w/2) :
    δ ≤ choose δ y ρ Δ w V ∧ choose δ y ρ Δ w V ≤ 1-δ :=
  (steer_control h sc lo hi big wl l half).2.2

theorem steer_product
    (h : |deficit y ρ Δ w V| ≤ A*√(L*w))
    (sc : Scale δ C K A B M) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) (half : n d s w = w/2) :
    |choose δ y ρ Δ w V-ρ| * √((n d s w:ℝ)*L) ≤ 2*A*L ∧
    (choose δ y ρ Δ w V-ρ)^2*(n d s w:ℝ) ≤ 4*A^2*L := by
  have np : 0 < (n d s w:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0<3) (sc.room big wl l).1)
  have lp := zero_lt_one.trans_le l
  have q := (steer_control h sc lo hi big wl l half).2.1
  constructor
  · have u := mul_le_mul_of_nonneg_right q (sqrt_nonneg ((n d s w:ℝ)*L))
    rw [mul_assoc (2*A),Real.mul_self_sqrt (by positivity)] at u
    exact le_of_mul_le_mul_right (by linarith only [u]) np
  · have u := pow_le_pow_left₀ (by positivity) q 2
    rw [mul_pow,mul_pow,sq_abs,sq_sqrt (by positivity)] at u
    exact le_of_mul_le_mul_right (by linarith only [u]) np

theorem steer_correct {g f R : ℝ}
    (h : |deficit y ρ Δ w V| ≤ A*√(L*w))
    (sc : Scale δ C K A B M) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) (half : n d s w = w/2)
    (near : |f-choose δ y ρ Δ w V*n d s w| + |R-(n d s w:ℝ)/2| ≤ C*√(n d s w*L))
    (corr : |g+(2*choose δ y ρ Δ w V-1)*(f-choose δ y ρ Δ w V*n d s w)-
      κ (choose δ y ρ Δ w V)*R| ≤ C*L) :
    κ ρ*R-(C+8*A*C+4*A^2)*L ≤ g+(2*ρ-1)*(f-ρ*n d s w) := by
  have dp := sc.dp
  obtain ⟨p,q⟩ := steer_product h sc lo hi big wl l half
  obtain ⟨u,v⟩ := steer_target h sc lo hi big wl l half
  exact (corrected (by linarith only [u,dp]) (by linarith only [v,dp])
    (by linarith only [lo,dp]) (by linarith only [hi,dp]) (zero_le_one.trans sc.cp)
    p q near corr).trans_eq (by ring)

end ThinMatmul.Border.Flex
end
