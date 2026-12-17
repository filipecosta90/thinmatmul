import UniformEarly

/-! Uniform clocks for the early range, before testing the
logarithmic threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
variable {A B X U V R M ε x : ℝ} {C n d e f p r w L t : ℕ}
variable {T : Mesh.Tariff}


theorem early_field (T : Mesh.Tariff) (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hv : 0≤X) :
    ∃ (C w : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      let h := cut 1 n
      let x := logb 2 n
      x ≤ windowRatio 1 * ((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*x ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 → ∀ e : ℕ, 0<e → (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε) →
        ∀ p r : ℕ, ∀ hp : 2≤p, 0<r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
          Mesh.Field.Run (Mesh.checking T) T C h w ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ hp r ((2:ℝ)^(envelope M x*x)) := by
  let P := Mesh.checking T
  obtain ⟨M,hm,clock⟩ := Mesh.Transition.time P T
  let U := 2+M
  have hu : 0 ≤ U := by unfold U;linarith
  let C := ⌈2*X*windowRatio 1⌉₊
  let w := Mesh.Field.wordLimit 1 U C (Mesh.power P T)
  refine ⟨C,w,M,hm,?_⟩
  have lim : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually clock,lim.eventually (eventually_ge_atTop 2),
    eventual_window zero_lt_one zero_lt_one,eventually_gt_atTop 1] with n hc hx win hn
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  have nn : 0 < (n:ℝ) := by linarith
  let x := logb 2 n
  have window := win _ _ (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos nn U))
    (Nat.le_ceil ((n:ℝ)^(1:ℝ)))
  obtain ⟨room,lo,hi,top⟩ := Mesh.Field.available zero_lt_one hu np window le_rfl (Mesh.power P T) C
  refine ⟨lo,hi,?_⟩
  intro ε pos small e he fit p r hp hr bound
  have vol : 0 < ((p^r:ℕ):ℝ) := by positivity
  have short := bit_capacity np window.hl
    (show ((r*PackedRam.width p:ℕ):ℝ) ≤ 2*logb 2 ((p^r:ℕ):ℝ) by
      rw [Nat.cast_mul];exact (field_log hp r).2) vol X hv bound
  have actual := win 1 _ (by decide) (Mesh.Field.height np (show 1 ≤ A+B by linarith))
  have f : (e:ℝ) ≤ 2^((A*B/2-ε)*x) := by
    rw [mul_comm _ x,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      show (2:ℝ)^x = n from Real.rpow_logb (by norm_num) (by norm_num) nn]
    exact fit
  have high : (2:ℝ)^(envelope M x*x) ≤ (n:ℝ)^U := by
    calc
      _ ≤ (2:ℝ)^(U*x) := rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (envelope_le hm hx) (by change 0 ≤ x; unfold x;linarith))
      _ = _ := by
        rw [mul_comm U,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          show (2:ℝ)^x = n from Real.rpow_logb (by norm_num) (by norm_num) nn]

  have out := Mesh.Field.rooted hp hr (hc A B ε ha hb ab pos small e he f) window.hh
    (by simpa only [one_mul] using actual.budget) short room
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left high (add_nonneg (Nat.cast_nonneg _) (by norm_num))) top)
  rw [exact_side (by omega : 0<n) A,exact_side (by omega : 0<n) B,
    Mesh.Transition.middle he (show 0 < logb 2 n by linarith)] at out
  exact out

end ThinMatmul.WordRAM.Uniform
