import MeshFamily
/-! Three reductions with explicit instruction count. Each passage
adds a simultaneous batch, a tiling of that batch and a row cover.
The base multiplication and the final orientation add two instructions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Mesh
open Scale Shape Real Filter
variable {n j C N : ℕ} {s : Size} {ad : Filtered C}
  {M : Meter C ad} {B A K : ℝ}

structure Rule (M : Meter C ad) (B K : ℝ) : Prop where
  cutoff : 2 ≤ B
  cost : 5 ≤ K
  step : ∀ (t : Size), B ≤ t.b → threshold t.a t.b ≤ t.c →
    t.x^(4/5:ℝ) * (Real.logb 2 t.x)^(1/5:ℝ) ≤ 3*t.b →
    ∃ u : Size, u.x ≤ t.x^(5/6:ℝ) ∧ ∀ E : ℝ, 0 ≤ E →
      ∀ j, Ready M u (u.x+E) j → Ready M t (t.x+E+K*psi t.x) (j+2)

theorem rules (M : Meter C ad) (hp : 0<C) (ha : 3*(C:ℝ)+100000 ≤ A)
    (copies : Supply C A N ad) : ∃ B : ℝ, Rule M B (40*(A+4)+10) := by
  obtain ⟨L,h⟩ := eventually_atTop.mp (data_eventually N (Nat.cast_pos.mpr hp))
  have p : (0:ℝ) < C := by positivity
  refine ⟨max L 2,le_max_right _ _,by linarith,?_⟩
  intro s large pad broad
  have curve : Curved s := ⟨(le_max_right ..).trans large,pad,broad⟩
  obtain ⟨n,hn,z⟩ := h s.x (((le_max_left ..).trans large).trans s.bx)
  obtain ⟨b⟩ := copies s curve n hn _ z (curve.gain_size z.choice)
  refine ⟨Batch.child (s:=s) z,(Batch.child_eq z).trans_le z.shrink,?_⟩
  intro E he j aux
  refine (b.step curve z ha he aux).mono ?_ le_rfl
  have one : 1 ≤ psi s.x := le_trans
    (Real.one_le_rpow (by linarith [z.choice.two] : 1 ≤ s.x) (by norm_num))
    (psi_ge (by linarith [z.choice.two]))
  have d := mul_le_mul_of_nonneg_left z.upper (by linarith : 0 ≤ A+4)
  linarith

theorem Rule.reduce (R : Rule M B K) (s : Size) (h : B ≤ s.b) :
    ∃ (x : ℝ) (u : Size), 1 ≤ x ∧ x ≤ s.x ∧ psi x ≤ 3*s.err ∧
      u.x ≤ x^(5/6:ℝ) ∧
      ∀ E : ℝ, 0 ≤ E → ∀ j, Ready M u (u.x+E) j →
        Ready M s (s.x+E+(K+1)*(1+psi x)) (j+3) := by
  have hb := R.cutoff.trans h
  have hp : 0 < s.b := by linarith
  obtain ⟨lo,hi⟩ := tile_bounds hb s.ba
  obtain ⟨hc,cb,_,eq⟩ := pad hp lo s.hc s.cb
  let t : Size := ⟨tile s.a s.b, s.b, max s.c (threshold (tile s.a s.b) s.b), hc.le, cb, lo⟩
  have et : t.x = exponent (tile s.a s.b) s.b s.c := eq.symm
  obtain ⟨lb,ub,ub'⟩ := limits hp lo s.hc s.cb
  rw [← et] at lb ub ub'
  have low : tile s.a s.b ≤ t.x := by linarith
  have one : 1 ≤ t.x := by linarith
  have top : t.x ≤ s.x := et.le.trans (exponent_mono hp lo hi s.hc s.cb)
  obtain ⟨u,ux,lift⟩ := R.step t h (le_max_right _ _) (width hb s.ba low ub')
  refine ⟨t.x, u, one, top, psi_bound hb s.ba low ub', ux, ?_⟩
  have pe := psi_nonneg (show 0 ≤ t.x by linarith)
  have budget : t.x + (s.a-t.a) ≤ s.x + psi t.x := by
    change t.x + (s.a-tile s.a s.b) ≤ _
    rcases hi.eq_or_lt with same|cut
    · rw [same]
      linarith
    have base : s.a+s.b ≤ s.x := (limits hp s.ba s.hc s.cb).1
    linarith [excess hb s.ba low cut]
  intro E he j rec
  refine (Ready.cover (s:=s) (t:=t) R.cost hi (rfl : t.b = s.b) (show s.c ≤ t.c from le_max_left ..)
    (lift E he j rec)).mono ?_ le_rfl
  linarith

theorem Rule.stages (R : Rule M B K) {x : ℝ} (hx : 1 ≤ x) (j : ℕ) (s : Size)
    (le : s.x ≤ x) (stop : contraction^[j] s.x ≤ psi x) :
    Ready M s (s.x+((K+1)*(B+1+j))*(1+psi x)) (1+3*j) := by
  have hk : 0 ≤ K := by linarith [R.cost]
  have hb : 0 ≤ B := by linarith [R.cutoff]
  have hp := psi_nonneg (show 0 ≤ x by linarith)
  induction j generalizing s with
  | zero =>
    change s.x ≤ psi x at stop
    refine (Ready.direct M (by linarith [R.cost] : 4 ≤ K) s).mono ?_ (by omega)
    push_cast
    have bigger : K ≤ (K+1)*(B+1+0) := by nlinarith
    exact add_le_add (le_refl _) (mul_le_mul bigger
      (by linarith [s.bx]) (by linarith [s.hb]) (by positivity))
  | succ j ih =>
    push_cast
    by_cases low : s.b ≤ B
    · refine (Ready.direct M (by linarith [R.cost] : 4 ≤ K) s).mono ?_ (by omega)
      have basic : K*(1+s.b) ≤ K*(1+B) := by gcongr
      have lhs : K*(1+B) ≤ (K+1)*(B+1+(j+1:ℝ)) := by nlinarith
      have rhs := le_mul_of_one_le_right (show 0 ≤ (K+1)*(B+1+(j+1:ℝ)) by positivity)
        (show 1 ≤ 1+psi x by linarith)
      linarith
    obtain ⟨y,u,hy,ys,_,uy,lift⟩ := R.reduce s (le_of_not_ge low)
    have yx := ys.trans le
    have ux := uy.trans ((power_drop hy).trans yx)
    have reach : contraction^[j] u.x ≤ psi x := by
      rw [Function.iterate_succ_apply] at stop
      apply le_trans _ stop
      exact iterate_mono (u.hb.trans u.bx) (uy.trans (Real.rpow_le_rpow
        (by linarith) ys (by norm_num))) j
    refine (lift _ (by positivity) _ (ih u ux reach)).mono ?_ (by omega)
    have pay := mul_le_mul_of_nonneg_left (psi_mono (show 0 ≤ y by linarith) yx)
      (show 0 ≤ K+1 by positivity)
    linarith

theorem Rule.growing (R : Rule M B K) (s : Size) :
    Ready M s (s.x+(3*(K+1)*(B+4))*(1+s.err)) 10 := by
  have hk : 0 ≤ K := by linarith [R.cost]
  have hb : 0 ≤ B := by linarith [R.cutoff]
  have he := s.err_nonneg
  by_cases low : s.b ≤ B
  · refine (Ready.direct M (by linarith [R.cost] : 4 ≤ K) s).mono ?_ (by omega)
    have basic : K*(1+s.b) ≤ K*(1+B) := by gcongr
    have bigger : K*(1+B) ≤ 3*(K+1)*(B+4) := by nlinarith
    have rhs := le_mul_of_one_le_right (show 0 ≤ 3*(K+1)*(B+4) by positivity)
      (show 1 ≤ 1+s.err by linarith)
    linarith
  obtain ⟨x,u,hx,_,pe,ux,lift⟩ := R.reduce s (le_of_not_ge low)
  have reach : contraction^[2] u.x ≤ psi x := by
    change (u.x^(5/6:ℝ))^(5/6:ℝ) ≤ _
    have hu := u.hb.trans u.bx
    exact le_trans (Real.rpow_le_rpow (by positivity)
      (Real.rpow_le_rpow hu ux (by norm_num)) (by norm_num)) (three_powers hx)
  have hp := psi_nonneg (show 0 ≤ x by linarith)
  have outer := R.stages hx 2 u (ux.trans (power_drop hx)) reach
  refine (lift _ (by positivity) _ outer).mono ?_ le_rfl
  push_cast
  have pay := mul_le_mul_of_nonneg_left (show 1+psi x ≤ 3*(1+s.err) by linarith)
    (show 0 ≤ (K+1)*(B+4) by positivity)
  linarith

end ThinMatmul.Aspect.Mesh
