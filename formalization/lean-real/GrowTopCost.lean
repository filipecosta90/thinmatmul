import GrowSharp

/-! Uniformly reserve the small rounding slack on both output sides,
the panel price and the integer number of copies. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real Topology
open Fine (size pow pos mono)
variable {δ x D b u y : ℝ}

theorem eventual_budget (hd : 0 < δ) (hD : 1 ≤ D) :
    ∀ᶠ x:ℝ in atTop, 1 ≤ x ∧ logb 2 x ≤ δ*x ∧
      1/x ≤ D*(Rate.ell x:ℝ)^3/√x ∧ D*(Rate.ell x:ℝ)^3/√x ≤ 1/6 := by
  have h := error_in_bits.const_mul (8*D)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.isLittleO_logb_id_atTop (b:=2)).def hd,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with x hx low hi
  have xp := zero_lt_one.trans_le hx
  have one : 1 ≤ (Rate.ell x:ℝ) := (log_one xp.le).trans (Nat.le_ceil _)
  have bracket : 1 ≤ D*(Rate.ell x:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ one)
  refine ⟨hx,?_,?_,?_⟩
  · simpa only [id,Real.norm_eq_abs,abs_of_pos xp] using
      (show logb 2 x ≤ δ*‖id x‖ from (le_abs_self _).trans (by simpa using low))
  · rw [div_le_div_iff₀ xp (by positivity),one_mul]
    exact (show √x ≤ x by nlinarith [sq_sqrt xp.le]).trans (le_mul_of_one_le_left xp.le bracket)
  · refine (drop_ceil xp.le hD (le_refl (8*D))).trans ?_
    rw [mul_div_assoc]
    exact hi.le

theorem fourth {q : ℝ} (hx : 1 ≤ x) (hb : 1/x ≤ b) (bu : b ≤ 1/6)
    (q1 : 1 ≤ q) (q2 : q ≤ 2) : (1+1/x)^4 ≤ (q+64*b)*(1/q-b) := by
  let t := 1/x
  have xp : 0 < x := zero_lt_one.trans_le hx
  have tp : 0 ≤ t := by unfold t; positivity
  have tu : t ≤ 1 := by unfold t; exact one_div_le_one_div_of_le zero_lt_one hx |>.trans (by simp)
  have e (i : ℕ) (hi : 1 ≤ i) : t^i ≤ t := by
    simpa using pow_le_of_le_one tp tu (show i≠0 by omega)
  change (1+t)^4 ≤ _
  have t1 : t ≤ b := hb
  have bound := mul_nonneg (tp.trans t1) (sub_nonneg.mpr bu)
  have qp : 0 < q := zero_lt_one.trans_le q1
  have inv : 1/2 ≤ 1/q := one_div_le_one_div_of_le qp q2
  have bp := tp.trans t1
  have u : q*(1/q)=1 := by field_simp
  linarith only [e 2 (by decide),e 3 (by decide),e 4 (by decide),bound,t1,tp,u,
    mul_le_mul_of_nonneg_left inv bp,mul_le_mul_of_nonneg_right q2 bp]

theorem side {a : ℝ} (xp : 0 < x) (h : logb 2 x ≤ a) :
    (size a:ℝ) ≤ (1+1/x)*pow a := by
  apply Fine.side_near
  rw [Fine.inverse,←one_div]
  exact one_div_le_one_div_of_le xp ((Real.logb_le_iff_le_rpow (by norm_num) xp).mp h)

theorem copies {u q : ℝ} (hx : 1 ≤ x) (hu : x ≤ u) (hb : 1/x ≤ b) (bu : b≤1/6)
    (q1 : 1 ≤ q) (q2 : q ≤ 2) :
    ∃ J:ℕ, u ≤ J ∧ (1+1/x)^2*u ≤ (J:ℝ)*(1/q-b) ∧
      (1+1/x)*J ≤ (q+64*b)*u := by
  have xp := zero_lt_one.trans_le hx
  have qp : 0 < q := zero_lt_one.trans_le q1
  have ap : 0 < 1/q-b := by linarith only [bu,one_div_le_one_div_of_le qp q2]
  have up := xp.trans_le hu
  have a : 1/q-b ≤ 1 := by
    linarith [show 0 ≤ 1/x by positivity,one_div_le_one_div_of_le zero_lt_one q1]
  let z := (1+1/x)^2*u/(1/q-b)
  have lb : u ≤ z := by
    rw [show z=(1+1/x)^2*u/(1/q-b) by rfl,le_div_iff₀ ap]
    exact (mul_le_of_le_one_right up.le a).trans
      (le_mul_of_one_le_left up.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have zp := up.trans_le lb
  have upper : (⌈z⌉₊:ℝ) ≤ (1+1/x)*z := by
    have l : 1 ≤ 1/x*z := by rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ xp,one_mul];exact hu.trans lb
    rw [add_mul,one_mul];linarith [Nat.ceil_lt_add_one zp.le]
  refine ⟨⌈z⌉₊,lb.trans (Nat.le_ceil _),(div_le_iff₀ ap).mp (Nat.le_ceil z),?_⟩
  refine (mul_le_mul_of_nonneg_left upper (by positivity : 0≤1+1/x)).trans ?_
  unfold z
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ ap]
  linarith only [mul_le_mul_of_nonneg_right (fourth hx hb bu q1 q2) up.le]

end ThinMatmul.Border.Grow
end
