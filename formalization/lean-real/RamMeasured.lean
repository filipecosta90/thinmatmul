import RamThinShapes
import RamDeadline

/-! The hardware uses an integer cut computed from the actual dimensions.
No real powers, logarithms or real constants occur in the selector.
Its width differs from the analytical cut by at most one. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (width width_bounds)
def measured (N f : ℕ) := min N.log2 ((f-1).log2/16)

noncomputable section
variable {A B γ δ ρ ε y : ℝ} {N d e f h t k : ℕ}

theorem log_cap (hn : 0 < N) : (N.log2:ℝ) ≤ logb 2 N := by
  rw [le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
  exact_mod_cast Nat.log2_self_le hn.ne'

theorem floor_cap (hn : 0 < N) (le : (k:ℝ) ≤ logb 2 N) : k ≤ N.log2 := by
  rw [le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast] at le
  exact (Nat.le_log2 hn.ne').mpr (by exact_mod_cast le)

theorem measured_gap (hb : 0 < B) (hn : 1 < N) (hf : f = ⌈(N:ℝ)^B⌉₊) :
    measured N f ≤ cut B N ∧ cut B N ≤ measured N f + 1 := by
  have np : 0 < N := by omega
  have ng : (1:ℝ) < N := by exact_mod_cast hn
  have f₀ : (N:ℝ)^B ≤ f := hf.symm ▸ Nat.le_ceil _
  have realF : (1:ℝ) < f := (Real.one_lt_rpow ng hb).trans_le f₀
  have fn : 2 ≤ f := by exact_mod_cast (show (1:ℝ)<f from realF)
  have floor : (f:ℝ) < (N:ℝ)^B+1 := by rw [hf];exact Nat.ceil_lt_add_one (by positivity)
  have bot : logb 2 (f-1:ℕ) ≤ B*logb 2 N := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by positivity : 0 < (N:ℝ))]
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < f-1 by omega))
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have above : B*logb 2 N ≤ (width f:ℝ) := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by positivity : 0 < (N:ℝ)),
      logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    exact f₀.trans (by exact_mod_cast (width_bounds fn).1)
  have p : 0 < logb 2 N := logb_pos (by norm_num) ng
  have large : ((cut B N):ℝ) ≤ fraction B * logb 2 N :=
    Nat.floor_le (mul_nonneg (fraction_pos hb).le p.le)
  have al := mul_le_mul_of_nonneg_right (show fraction B ≤ 1 from min_le_left ..) p.le
  have bl := mul_le_mul_of_nonneg_right (show fraction B ≤ B/16 from min_le_right ..) p.le
  constructor
  · apply Nat.le_floor
    unfold fraction
    rw [min_mul_of_nonneg _ _ p.le]
    apply le_min
    · exact (Nat.cast_le.mpr (min_le_left ..)).trans (by simpa using log_cap np)
    · have hi : measured N f * 16 ≤ (f-1).log2 :=
        (Nat.mul_le_mul_right 16 (min_le_right ..)).trans (Nat.div_mul_le_self _ 16)
      have z : (measured N f:ℝ)*16 ≤ ((f-1).log2:ℝ) := by exact_mod_cast hi
      linarith only [z,(log_cap (by omega : 0 < f-1)).trans bot]
  · have nbd := floor_cap np (k:=cut B N) (large.trans (by simpa using al))
    have fbd : 16*cut B N ≤ width f := by
      have z : (16:ℝ)*cut B N ≤ (width f:ℝ) := by linarith only [large,bl,above]
      exact_mod_cast z
    unfold measured
    unfold PackedRam.width at fbd
    omega

theorem Window.measured (w : Window N B ε d f (cut B N))
    (hb : 0 < B) (hf : f = ⌈(N:ℝ)^B⌉₊) (big : 3 ≤ cut B N) :
    Window N B ε d f (WordRAM.measured N f) := by
  have hn : 1 < N := by exact_mod_cast w.hn
  obtain ⟨le,other⟩ := measured_gap hb hn hf
  have high := Nat.lt_floor_add_one (fraction B*logb 2 N)
  have low : fraction B*logb 2 N < (cut B N:ℝ)+1 := high
  have lt : 0 < WordRAM.measured N f := by omega
  have c : (cut B N:ℝ)+1 ≤ 2*WordRAM.measured N f := by exact_mod_cast
    (show cut B N+1 ≤ 2*WordRAM.measured N f by omega)
  refine ⟨w.hn,lt,(Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 16 le)).trans w.budget,le.trans w.long,?_,?_,?_⟩
  · rw [windowRatio,div_mul_eq_mul_div,le_div_iff₀ (fraction_pos hb),mul_comm]
    exact low.le.trans c
  · exact (Real.logb_le_logb_of_le (by norm_num) (by positivity) (Nat.cast_le.mpr le)).trans w.tiny
  exact (Nat.cast_le.mpr le).trans w.short

theorem ThinShape.restrict (s : ThinShape δ ρ ε y d e f h t) (hk : 0 < k) (le : k ≤ h) :
    ThinShape δ ρ ε y d e f k t :=
  {s with lanes := (div_le_div_of_nonneg_right ((lg_le hk (hk.trans_le le)).mpr le)
    (by positivity)).trans s.lanes}

theorem all_measured (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) :
    ∃ δ ρ ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ t : ℕ, 0 < t → ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      let h := measured N f
      0 < d ∧ 0 < f ∧ e ≤ d ∧ e ≤ f ∧ Window N B ((A*B/(A+B)-γ)/4) d f h ∧
        ∃ y : ℝ, ThinShape δ ρ ε y d e f h t := by
  obtain ⟨δ,ρ,ε,hδ,small,_,grow⟩ := all_thin ha hb hg gap
  refine ⟨δ,ρ,ε,hδ,small,?_⟩
  intro t ht
  have size : Tendsto (fun N : ℕ => logb 2 N) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow t ht,size.eventually (eventually_ge_atTop (3/fraction B))] with N now limit
  intro e he le d f h
  obtain ⟨hd,hf,x,y,w,u,shape⟩ := now e he le
  have large : 3 ≤ cut B N := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat,mul_comm]
    exact (div_le_iff₀ (fraction_pos hb)).mp limit
  have current := w.measured hb rfl large
  exact ⟨hd,hf,x,y,current,u,shape.restrict current.hh
    (measured_gap hb (by exact_mod_cast w.hn) rfl).1⟩

theorem eventual_measured (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (ht : 0 < t) :
    ∃ δ ρ ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      let h := measured N f
      0 < d ∧ 0 < f ∧ e ≤ d ∧ e ≤ f ∧ Window N B ((A*B/(A+B)-γ)/4) d f h ∧
        ∃ y : ℝ, ThinShape δ ρ ε y d e f h t := by
  obtain ⟨δ,ρ,ε,h,k,r⟩ := all_measured ha hb hg gap
  exact ⟨δ,ρ,ε,h,k,r t ht⟩

end
end ThinMatmul.WordRAM
