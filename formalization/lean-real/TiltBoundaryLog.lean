import TiltBoundaryStep

/-! The uniform and sharp estimates on the logarithmic scale.
Both produce a single integral bilinear program before any ring
of coefficients is selected. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real Filter Topology ShortListScale
open SharpBoundary
noncomputable section

variable {ρ δ η ε : ℝ} {L : ℕ} {xs ds es : ℕ → ℝ}

theorem Transfer.uniformLog (h : Transfer δ L) (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ x : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      Achieves ρ x Δ (R*err Δ x) := by
  obtain ⟨A,D,ha,d,j,f⟩ := h.wide lo hi
  have a := zero_le_one.trans ha
  have hk : 0 < κ ρ := mul_pos (mul_pos (by norm_num) (hd.trans_le lo)) (by linarith)
  obtain ⟨m,good⟩ := cutoff A L D hk
  let t := max j m
  have cut : Prepared A L D (κ ρ) t := ⟨good.1.trans (le_max_right _ _),
    fun _ w => good.2 _ ((le_max_right _ _).trans w)⟩
  let R := max (coarseCost A (κ ρ) A) (fallback (κ ρ) t)
  have tp : 0 < t := lt_of_lt_of_le (by decide) cut.1
  refine ⟨R,lt_of_lt_of_le (by unfold fallback; positivity) (le_max_right _ _),?_⟩
  filter_upwards [eventually_ge_atTop (3*(t:ℝ)^2*Φ t)] with x hx
  intro Δ pos unit
  by_cases fit : t ≤ selected (κ ρ) Δ x
  · obtain ⟨_,budget,_,M,_,hm,w,work⟩ :=
      coarse_step a (Nat.cast_nonneg L) d hk a pos unit cut fit
        (le_max_left _ (fallback (κ ρ) t))
    exact f.crop ((le_max_left _ _).trans fit) hm budget w work
  · have bill := direct_fallback hk pos unit cut.1 hx (lt_of_not_ge fit)
      (by linarith : 0 ≤ 2*(1-ρ)) (by linarith : 0 ≤ 2*ρ) (by ring)
      (le_max_right (coarseCost A (κ ρ) A) _)
    obtain ⟨P,ok,_,cost⟩ := Straight.direct (side (2*(1-ρ)) x) (side (2*ρ) x)
      (side (κ ρ+Δ) x)
    refine ⟨P,ok,le_trans (Nat.cast_le.mpr cost) (le_trans ?_ bill)⟩
    unfold side directCount
    apply Nat.cast_le.mpr
    exact le_of_eq (by ring)

theorem Transfer.sharpLog (h : Transfer δ L) (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (he : 0 < ε) (hx : Tendsto xs atTop atTop) (pos : ∀ᶠ i in atTop, 0 < ds i)
    (hs : Tendsto ds atTop (𝓝 0)) (hξ : Tendsto (fun i => xi (xs i)/ds i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Achieves ρ (xs i) (ds i) ((1/(2*(κ ρ)^2)+ε)*(ds i)^2) := by
  obtain ⟨A,D,ha,d,j,f⟩ := h.wide lo hi
  have a := zero_le_one.trans ha
  have hk : 0 < κ ρ := mul_pos (mul_pos (by norm_num) (hd.trans_le lo)) (by linarith)
  have high := sharp_scales (Nat.cast_nonneg L) d a hk a he hx pos hs hξ
  have room := selected_available hk hx hs (show 2 ≤ max j 513 by omega)
  filter_upwards [high,room,pos] with i cost av zp
  obtain ⟨M,_,m,size,work⟩ := cost
  obtain ⟨enough,hn⟩ := max_le_iff.mp av.1
  exact f.round enough hn m av.2.2.1 hk zp.le size work

theorem Transfer.squareLog (h : Transfer δ L) (half : δ ≤ 1/2)
    (lo : 0 < η) (hi : η < 1) (hx : Tendsto xs atTop atTop)
    (pos : ∀ᶠ i in atTop, 0 < es i) (he : Tendsto es atTop (𝓝 0))
    (small : Tendsto (fun i => xi (xs i)^2/es i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Achieves (1/2) (xs i) (gap (1-η) (es i)) (es i) := by
  obtain ⟨A,D,ha,d,j,f⟩ := h.wide half (by linarith)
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

end
end ThinMatmul.Cascade
