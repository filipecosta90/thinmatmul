import RamLog

/-! A logarithmic cut width simultaneously supports the addressing
budget and the grouping loss in the thin-width inequality. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (width width_bounds blocks blocks_bounds)
noncomputable section
variable {N Q R b ε : ℝ} {h d f s C p r : ℕ}


def fraction (b : ℝ) := min 1 (b/16)
def cut (b N : ℝ) := ⌊fraction b * logb 2 N⌋₊
def windowRatio (b : ℝ) := 2 / fraction b

structure Window (N b ε : ℝ) (d f h : ℕ) : Prop where
  hn : 1 < N
  hh : 0 < h
  budget : 2^(16*h) ≤ d*f
  long : h ≤ f
  hl : logb 2 N ≤ windowRatio b * h
  tiny : logb 2 h ≤ ε * logb 2 N
  short : (h : ℝ) ≤ logb 2 N

theorem fraction_pos (hb : 0 < b) : 0 < fraction b := by unfold fraction;positivity

theorem ratio_pos (hb : 0 < b) : 0 < windowRatio b :=
  div_pos (by norm_num) (fraction_pos hb)

private theorem window_aux {x : ℝ} (hx : 0 < x) (he : 0 < ε)
    (room : 2*logb 2 (2/(ε*log 2))/ε ≤ x) : logb 2 x ≤ ε*x := by
  have lh : 0 < log 2 := log_pos (by norm_num)
  have law : x = 2/(ε*log 2) * (ε*log 2*x/2) := by
    field_simp
  have le : logb 2 (ε*log 2*x/2) ≤ ε*x/2 := by
    rw [logb,div_le_iff₀ lh]
    exact (log_le_sub_one_of_pos (by positivity : 0 < ε*log 2*x/2)).trans
      (by linarith)
  have e := (div_le_iff₀ he).mp room
  conv_lhs => rw [law,logb_mul (by positivity) (by positivity)]
  linarith

theorem window_of_size (hb : 0 < b) (he : 0 < ε) (hn : 1 < N)
    (large : windowRatio b ≤ logb 2 N)
    (room : 2*logb 2 (2/(ε*log 2))/ε ≤ logb 2 N)
    (hd : 0 < d) (out : N^b ≤ f) : Window N b ε d f (cut b N) := by
  let L := logb 2 N
  let h := cut b N
  have lp : 0 < L := logb_pos (by norm_num) hn
  have fp := fraction_pos hb
  have frac : fraction b ≤ 1 := min_le_left ..
  have low : 2 ≤ fraction b*L := by
    have x := (div_le_iff₀ fp).mp large
    rwa [mul_comm]
  have below : (h:ℝ) ≤ fraction b*L := Nat.floor_le (mul_nonneg fp.le lp.le)
  have edge : fraction b*L < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : 0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith)
  have short := below.trans (mul_le_of_le_one_left lp.le frac)
  have length : 16*(h:ℝ) ≤ b*L := by
    have le := below.trans (mul_le_mul_of_nonneg_right
      (show fraction b ≤ b/16 from min_le_right ..) lp.le)
    linarith
  have win : 2^(16*h) ≤ f := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans ?_ out
    rw [← le_logb_iff_rpow_le (by norm_num) (by positivity),
      logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < N)]
    exact length
  have long := (Nat.lt_two_pow_self (n:=h)).le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega : h ≤ 16*h)).trans win)
  refine ⟨hn,hh,win.trans (Nat.le_mul_of_pos_left _ hd),long,?_,?_,short⟩
  · rw [windowRatio,div_mul_eq_mul_div,le_div_iff₀ fp]
    change L*fraction b ≤ 2*h
    linarith
  · exact (logb_le_logb_of_le (by norm_num) (by positivity : 0 < (h:ℝ)) short).trans
      (window_aux lp he room)

theorem eventual_window (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d f : ℕ, 0 < d → (N:ℝ)^b ≤ f →
      Window N b ε d f (cut b N) := by
  have grow : Tendsto (fun N : ℕ => logb 2 N) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),grow.eventually (eventually_ge_atTop (windowRatio b)),
    grow.eventually (eventually_ge_atTop (2*logb 2 (2/(ε*log 2))/ε))]
    with N hn a c
  exact fun _ _ => window_of_size hb he (by exact_mod_cast hn) a c

end
end ThinMatmul.WordRAM
