import TiltPrice

/-! The same three integers fix the search before the side lengths,
the width and the sequence approaching the threshold are given. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open Topology SharpBoundary
variable {g : Engine t L} {η ε : ℝ} {xs ds es : ℕ → ℝ}

theorem Engine.uniformLog (h : g.Ready C D) (cp : 1 ≤ C) (ac : slack L+42 ≤ C) (d : 0 ≤ D) (hd : 0 < (1/(t:ℝ))) (lo : (1/(t:ℝ)) ≤ ρ) (hi : ρ ≤ 1-(1/(t:ℝ))) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ x : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      Achieved g ρ x Δ (R*err Δ x) := by
  let A := 1+3*C
  have ha : 1 ≤ A := by unfold A;linarith
  let j := max 513 g.start
  have f : Priced g ρ A D j := h.priced cp ac lo hi
  have a := zero_le_one.trans ha
  have hk : 0 < κ ρ := mul_pos (mul_pos (by norm_num) (hd.trans_le lo)) (by linarith)
  obtain ⟨m,good⟩ := cutoff A L D hk
  let t := max j m
  have cut : Prepared A L D (κ ρ) t := ⟨good.1.trans (le_max_right _ _),
    fun _ w => good.2 _ ((le_max_right _ _).trans w)⟩
  let R := max (coarseCost A (κ ρ) A) (SharpBoundary.fallback (κ ρ) t)
  have tp : 0 < t := lt_of_lt_of_le (by decide) cut.1
  refine ⟨R,lt_of_lt_of_le (by unfold SharpBoundary.fallback; positivity) (le_max_right _ _),?_⟩
  filter_upwards [eventually_ge_atTop (3*(t:ℝ)^2*Φ t)] with x hx
  intro Δ pos unit
  by_cases fit : t ≤ selected (κ ρ) Δ x
  · obtain ⟨_,budget,_,M,_,hm,w,work⟩ :=
      coarse_step a (Nat.cast_nonneg L) d hk a pos unit cut fit
        (le_max_left _ (SharpBoundary.fallback (κ ρ) t))
    exact f.crop ((le_max_left _ _).trans fit) hm budget w work
  · have bill := direct_fallback hk pos unit cut.1 hx (lt_of_not_ge fit)
      (by linarith : 0 ≤ 2*(1-ρ)) (by linarith : 0 ≤ 2*ρ) (by ring)
      (le_max_right (coarseCost A (κ ρ) A) _)
    unfold Achieved
    refine le_trans (Nat.cast_le.mpr (g.direct _ _ _)) (le_trans ?_ bill)
    unfold rows cols side directCount
    apply Nat.cast_le.mpr
    exact le_of_eq (by ring)

theorem Engine.sharpLog (h : g.Ready C D) (cp : 1 ≤ C) (ac : slack L+42 ≤ C) (d : 0 ≤ D) (hd : 0 < (1/(t:ℝ))) (lo : (1/(t:ℝ)) ≤ ρ) (hi : ρ ≤ 1-(1/(t:ℝ)))
    (he : 0 < ε) (hx : Tendsto xs atTop atTop) (pos : ∀ᶠ i in atTop, 0 < ds i)
    (hs : Tendsto ds atTop (𝓝 0)) (hξ : Tendsto (fun i => xi (xs i)/ds i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Achieved g ρ (xs i) (ds i) ((1/(2*(κ ρ)^2)+ε)*(ds i)^2) := by
  let A := 1+3*C
  have ha : 1 ≤ A := by unfold A;linarith
  let j := max 513 g.start
  have f : Priced g ρ A D j := h.priced cp ac lo hi
  have a := zero_le_one.trans ha
  have hk : 0 < κ ρ := mul_pos (mul_pos (by norm_num) (hd.trans_le lo)) (by linarith)
  have high := sharp_scales (Nat.cast_nonneg L) d a hk a he hx pos hs hξ
  have room := selected_available hk hx hs (show 2 ≤ max j 513 by omega)
  filter_upwards [high,room,pos] with i cost av zp
  obtain ⟨M,_,m,size,work⟩ := cost
  obtain ⟨enough,hn⟩ := max_le_iff.mp av.1
  exact f.round enough hn m av.2.2.1 hk zp.le size work

theorem Engine.squareLog (h : g.Ready C D) (cp : 1 ≤ C) (ac : slack L+42 ≤ C) (d : 0 ≤ D) (half : (1/(t:ℝ)) ≤ 1/2)
    (lo : 0 < η) (hi : η < 1) (hx : Tendsto xs atTop atTop)
    (pos : ∀ᶠ i in atTop, 0 < es i) (he : Tendsto es atTop (𝓝 0))
    (small : Tendsto (fun i => xi (xs i)^2/es i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Achieved g (1/2) (xs i) (gap (1-η) (es i)) (es i) := by
  let A := 1+3*C
  have ha : 1 ≤ A := by unfold A;linarith
  let j := max 513 g.start
  have f : Priced g (1/2) A D j := h.priced cp ac half (by linarith)
  have a := zero_le_one.trans ha
  have hk : κ (1/2) = 1/2 := by norm_num [κ]
  have high := square_upper (Nat.cast_nonneg L) d a a lo hi hx pos he small
  have room := selected_available (by norm_num : (0:ℝ) < 1/2) hx
    (gap_zero (1-η) he) (show 2 ≤ max j 513 by omega)
  filter_upwards [high,room,pos] with i cost av ep
  obtain ⟨M,_,m,size,work⟩ := cost
  obtain ⟨enough,hn⟩ := max_le_iff.mp av.1
  have gp : 0 ≤ gap (1-η) (es i) := mul_nonneg (by linarith) (sqrt_nonneg _)
  exact f.round enough hn m av.2.2.1 (by rw [hk]; norm_num) gp (by rw [hk]; exact size) work

end ThinMatmul.Cascade.Compile.Guarded.First
