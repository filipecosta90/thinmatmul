import RamScriptLast

/-! A polynomial template builder times any fixed power of the
logarithm fits a square-root-of-area construction budget. The
inequality is stated for the exact compilation charge on each legal
tape. The logarithm is rounded up to allow bit lengths. -/
namespace ThinMatmul.WordRAM
open Filter Real
open PackedRam (blocks lanes)
variable {A : ℝ} {d e f g t D G j k N s a b c : ℕ}

theorem log_steps (ha : 0 < A) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ⌈logb 2 (N:ℝ)⌉₊ ≤ 2*root ⌈(N:ℝ)^A⌉₊ t := by
  have tp : 0 < (t:ℝ) := by positivity
  filter_upwards [eventual_window (b:=16) (by norm_num) (show 0 < A/t by positivity)]
    with N grow
  let d := ⌈(N:ℝ)^A⌉₊
  have win := grow 1 _ (by decide) (Nat.le_ceil _)
  have hn : 0 < (N:ℝ) := zero_lt_one.trans win.hn
  have dp : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hp := win.hh
  have up : cut 16 N ^t ≤ d := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity)
      (by positivity)).mp
    rw [Nat.cast_pow,Real.logb_pow,Real.logb_rpow_eq_mul_logb_of_pos hn]
    have bound := mul_le_mul_of_nonneg_left win.tiny tp.le
    exact bound.trans (le_of_eq (by field_simp))
  have fit : cut 16 N ≤ root d t := by
    by_contra! fail
    exact (not_lt.mpr (up.trans (root_ok dp ht).1))
      (Nat.pow_lt_pow_left fail ht.ne')
  have low := Nat.lt_floor_add_one (logb 2 (N:ℝ))
  have gap : logb 2 (N:ℝ) < (cut 16 N:ℝ)+1 := by
    simp only [cut,show fraction 16 = 1 by norm_num [fraction],one_mul]
    exact low
  apply Nat.ceil_le.mpr
  refine gap.le.trans ?_
  exact_mod_cast (by omega : cut 16 N + 1 ≤ 2*root d t)

theorem required_bound (hd : 0 < d) (hf : 0 < f) (hg : 0 < g) (ht : 0 < t) :
    root d t ≤ required d f g t ∧ (required d f g t)^t ≤ 4^t*(d*f) := by
  have p := Nat.pos_of_mul_pos_right (hf.trans_le (PackedRam.blocks_bounds f hg).1)
  have cols := root_ok p ht
  have rows := root_ok hd ht
  have hc : 0 < root (blocks f g) t := by
    by_contra! h
    have r := cols.1
    rw [Nat.eq_zero_of_le_zero h,zero_pow ht.ne'] at r
    omega
  have group := PackedRam.blocks_min hg (Nat.le_mul_of_pos_right f hg)
  refine ⟨Nat.le_mul_of_pos_right _ hc,?_⟩
  have upper := rounded_area (D:=1) rows cols (n:=required d f g t)
    (by rw [one_mul];exact le_rfl)
  rw [mul_one] at upper
  exact upper.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ group))

noncomputable def setupCap (G s j k N : ℕ) := G*s^j * ⌈logb 2 (N:ℝ)⌉₊^k

theorem polylog_cap (log : ⌈logb 2 (N:ℝ)⌉₊ ≤ 2*s) :
    setupCap G s j k N ≤ (G*2^k)*s^(j+k) := by
  refine (Nat.mul_le_mul_left (G*s^j) (Nat.pow_le_pow_left log k)).trans (le_of_eq ?_)
  rw [pow_add,mul_pow];ring

theorem half_bill {x y z : ℕ} (u : Named x y z)
    (hd : 0 < d) (hf : 0 < f) (hg : 0 < g) (ht : 2*(j+k+4) ≤ t)
    (big : Named.price D (G*2^k) ≤ root d t)
    (logs : ⌈logb 2 (N:ℝ)⌉₊ ≤ 2*root d t)
    (width : u.emit.width x y z ≤ D*required d f g t)
    (build op : ℕ) (gen : build ≤ setupCap G (required d f g t) j k N)
    (read : op ≤ setupCap G (required d f g t) j k N) :
    (u.charge build op)^2 ≤ 4^t * (d*f) := by
  have tp : 0 < t := by omega
  obtain ⟨lo,hi⟩ := required_bound hd hf hg tp
  have size := big.trans lo
  have pos : 0 < required d f g t := by
    exact lt_of_lt_of_le (by unfold Named.price;positivity) size
  have cap := polylog_cap (G:=G) (j:=j) (k:=k)
    (logs.trans (Nat.mul_le_mul_left 2 lo))
  have cost := u.amortize width pos (gen.trans cap) (read.trans cap) size le_rfl
  refine (Nat.pow_le_pow_left cost 2).trans (le_trans ?_ hi)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right pos (by omega)

end ThinMatmul.WordRAM
