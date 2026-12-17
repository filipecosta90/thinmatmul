import BorderPass
import GroupRefresh
import StraightRates
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {a b c x y D : ℝ}

def scale (x : ℕ) := (x+2).log2+1

def gain (z : Fin 3 → ℝ) (i : Fin 3) := 4*z (i+1)*z (i+2)

theorem gain_range {z : Fin 3 → ℝ} (h : Refresh.Valid z) (i : Fin 3) :
    0 ≤ gain z i ∧ gain z i ≤ 1 := by
  unfold gain
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) (h.1 _)) (h.1 _)
  have e := h.2
  rw [Fin.sum_univ_three] at e
  have r : z (i+1) + z (i+2) ≤ 1 := by
    have g (i : Fin 3) : z i+z (i+1)+z (i+2)=1 := by
      rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
      · exact e
      · change z 1+z 2+z 0=1
        linarith
      · change z 2+z 0+z 1=1
        linarith
    linarith [g i,h.1 i]
  nlinarith [h.1 (i+1),h.1 (i+2),sq_nonneg (z (i+1)-z (i+2))]

theorem curve_fit (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ z, Refresh.Valid z ∧ gain z 0 * Shape.curve a b c = c ∧
      gain z 1 * Shape.curve a b c = a ∧ gain z 2 * Shape.curve a b c = b := by
  let v : Fin 3 → MultiState.Leg := fun i => if i=0 then .x else if i=1 then .y else .z
  let t := Shape.z a b c ∘ v
  refine ⟨t,⟨fun i => (Shape.z_pos ha hb hc _).le,?_⟩,?_,?_,?_⟩
  · rw [Fin.sum_univ_three]
    exact Shape.z_sum ha hb hc
  · exact Shape.gain_identity ha hb hc .x
  · exact Shape.gain_identity ha hb hc .y
  · exact Shape.gain_identity ha hb hc .z

def Cost (K : Type u) [Field K] (a b c y : ℝ) :=
  ∃ r : ℕ, Ranked r (multiplication K (Aspect.side a) (Aspect.side b) (Aspect.side c)) ∧ (r:ℝ) ≤ 2^y

theorem Cost.mono {a' b' c' : ℝ} (p : Cost K a b c x)
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (le : x ≤ y) : Cost K a' b' c' y := by
  obtain ⟨r,h,g⟩ := p
  exact ⟨r,h.transfer (crop K (side_mono ha) (side_mono hb) (side_mono hc)),
    g.trans (rpow_le_rpow_of_exponent_le (by norm_num) le)⟩

theorem Cost.tile {a' : ℝ} (p : Cost K a b c x) (le : a ≤ a') :
    Cost K a' b c (x+(a'-a)+1) := by
  obtain ⟨r,h,g⟩ := p
  let m := Aspect.side (a'-a)
  have q := h.multiply (ordinary_rank K m 1 1)
  simp only [one_mul,mul_one] at q
  refine ⟨r*m,q.transfer (crop K (side_mul (by linarith : a'≤a+(a'-a))) le_rfl le_rfl),?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul g (high_side (sub_nonneg.mpr le)) (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),add_assoc x]

theorem ordinary (K : Type u) [Field K] (s : Size) :
    Cost K s.a s.b s.c (s.x+s.b+3) := by
  refine ⟨_,ordinary_rank K _ _ _,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul (high_side s.hc) (high_side (s.hb.trans s.ba))
    (by positivity) (by positivity)) (high_side s.hb) (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [s.cb,s.area])

theorem scale_le {X : ℕ} (hb : 1 ≤ b) (hi : (X:ℝ) ≤ 3*b^2+1) :
    (scale X:ℝ) ≤ 5 * logb 2 (2+b) := by
  have lo := log_one (x:=b) (by linarith)
  have n : (2:ℝ)^((X+2).log2) ≤ (2+b)^4 := by
    have lim : 2^((X+2).log2) ≤ X+2 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self _ (by omega)
    apply le_trans (show (2:ℝ)^((X+2).log2) ≤ X+2 by exact_mod_cast lim)
    nlinarith [sq_nonneg (b^2-1),show 0 ≤ b^3 by positivity]
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) n
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at h
  dsimp only [scale]
  push_cast at h ⊢
  linarith

def Core (K : Type u) [Field K] (D : ℝ) (X : ℕ) :=
  ∀ x : ℕ, X ≤ x → ∀ z, Refresh.Valid z →
    Cost K (gain z 1*x) (gain z 2*x) (gain z 0*x) (x+D*(scale x:ℝ)^2)

end ThinMatmul.Border.Global
