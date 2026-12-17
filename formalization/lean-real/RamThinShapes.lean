import RamThinBounds

/-! Rounded powers of an arbitrary size parameter, with any width below
the fixed thin threshold. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


open Filter

theorem all_thin (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) :
    ∃ δ ρ ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ε = 2*(A*B/(A+B)-γ)/(A+B) ∧
      ∀ t : ℕ, 0 < t → ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      let h := cut B N
      0 < d ∧ 0 < f ∧ e ≤ d ∧ e ≤ f ∧ Window N B ((A*B/(A+B)-γ)/4) d f h ∧
        ∃ y : ℝ, ThinShape δ ρ ε y d e f h t := by
  let ρ := B/(A+B)
  have hh : 0 < A+B := by positivity
  have pp : 0 < ρ := by unfold ρ; positivity
  have qq : ρ < 1 := (div_lt_one hh).mpr (by linarith)
  refine ⟨min ρ (1-ρ),ρ,_,lt_min pp (by linarith),
    by linarith [min_le_left ρ (1-ρ),min_le_right ρ (1-ρ)],rfl,?_⟩
  intro t ht
  have grow : Tendsto lg atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have small : 0 < (A*B/(A+B)-γ)/4 := div_pos (sub_pos.mpr gap) (by norm_num)
  filter_upwards [eventual_window hb small,eventually_gt_atTop (1:ℕ),
    grow.eventually (eventually_ge_atTop (4*t/(A*B/(A+B)-γ)))] with N window hn large
  intro e ep le d f h
  have dp := (lg_ceiling hn ha ht).1
  have fp := (lg_ceiling hn hb ht).1
  have ready := window d f dp (Nat.le_ceil _)
  have side {x : ℝ} (good : A*B/(A+B) ≤ x) : e ≤ ⌈(N:ℝ)^x⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    refine le.trans ((rpow_le_rpow_of_exponent_le ?_ (gap.le.trans good)).trans (Nat.le_ceil _))
    exact_mod_cast hn.le
  exact ⟨dp,fp,side ((div_le_iff₀ hh).mpr (by nlinarith)),
    side ((div_le_iff₀ hh).mpr (by nlinarith)),ready,
    _,scaled_shape ha hb hg gap ht hn large ep le ready.tiny⟩

theorem eventual_thin (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (ht : 0 < t) :
    ∃ δ ρ ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ε = 2*(A*B/(A+B)-γ)/(A+B) ∧
      ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      let h := cut B N
      0 < d ∧ 0 < f ∧ e ≤ d ∧ e ≤ f ∧ Window N B ((A*B/(A+B)-γ)/4) d f h ∧
        ∃ y : ℝ, ThinShape δ ρ ε y d e f h t := by
  obtain ⟨δ,ρ,ε,h,k,g,r⟩ := all_thin ha hb hg gap
  exact ⟨δ,ρ,ε,h,k,g,r t ht⟩

end
end ThinMatmul.WordRAM
