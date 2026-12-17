import AspectGeometry
import AspectScale

/-!
# Three reductions for the uniform-rectangles companion

A predicate on sorted binary logarithms records the available log cost.
The circuit operations used as inputs are listed in `Rules`. In particular
the local step only applies once the tile is wide enough. Every recursive
call chooses a fresh tile before invoking that step.
-/
namespace ThinMatmul.Aspect
open Shape
noncomputable section

structure Size where
  a : ℝ
  b : ℝ
  c : ℝ
  hc : 0 ≤ c
  cb : c ≤ b
  ba : b ≤ a

def Size.x (s : Size) := exponent s.a s.b s.c
def Size.err (s : Size) := min (psi (s.a+s.b)) (chi s.b)

theorem Size.hb (s : Size) : 0 ≤ s.b := s.hc.trans s.cb

theorem Size.bx (s : Size) : s.b ≤ s.x := by
  rcases s.hb.eq_or_lt with h|h
  · have hc := s.hc.antisymm' (s.cb.trans_eq h.symm)
    rw [Size.x, hc, zero]
    linarith [s.ba]
  have lo := (limits h s.ba s.hc s.cb).1
  exact le_trans (by linarith [s.ba]) lo

theorem Size.err_nonneg (s : Size) : 0 ≤ s.err :=
  le_min (psi_nonneg (add_nonneg (s.hb.trans s.ba) s.hb)) (chi_nonneg s.hb)

/-- The local reduction is needed only above a fixed cutoff, on the
curved side of the threshold, and at width at least x^(4/5) log^(1/5)(x)/3.
The bound x^(5/6) allows slack in the outer problem's size. -/
structure Rules (P : Size → ℝ → Prop) (B K : ℝ) : Prop where
  cutoff : 2 ≤ B
  cost : 1 ≤ K
  mono : ∀ {s : Size} {w v : ℝ}, P s w → w ≤ v → P s v
  direct : ∀ s, P s (s.x + K*(1+s.b))
  cover : ∀ (s t : Size) {w : ℝ}, B ≤ s.b →
    t.a = tile s.a s.b → t.b = s.b → t.c = max s.c (threshold t.a s.b) →
    P t w → P s (w + (s.a-t.a) + K)
  step : ∀ (t : Size), B ≤ t.b → threshold t.a t.b ≤ t.c →
    t.x^(4/5:ℝ) * (Real.logb 2 t.x)^(1/5:ℝ) ≤ 3*t.b →
    ∃ u : Size, u.x ≤ t.x^(5/6:ℝ) ∧
      ∀ E : ℝ, 0 ≤ E → P u (u.x+E) → P t (t.x+E+K*psi t.x)

variable {P : Size → ℝ → Prop} {B K : ℝ}

/-- Pad after cutting the long side. Charge the tiling excess only if
the cut is strict. -/
theorem one_step (R : Rules P B K) (s : Size) (h : B ≤ s.b) :
    ∃ (x : ℝ) (u : Size), 1 ≤ x ∧ x ≤ s.x ∧ psi x ≤ 3*s.err ∧
      u.x ≤ x^(5/6:ℝ) ∧
      ∀ E : ℝ, 0 ≤ E → P u (u.x+E) →
        P s (s.x+E+(K+1)*(1+psi x)) := by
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
  intro E he rec
  exact R.mono (R.cover s t h rfl rfl rfl (lift E he rec)) (by linarith)

theorem power_drop {x : ℝ} (h : 1 ≤ x) : x^(5/6:ℝ) ≤ x :=
  (Real.rpow_le_rpow_of_exponent_le h (show (5/6:ℝ) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one x)

/-- After three reductions direct multiplication fits in the first tile's
error, since (5/6)^3 < 3/5. -/
theorem three_powers {x : ℝ} (h : 1 ≤ x) :
    ((x^(5/6:ℝ))^(5/6:ℝ))^(5/6:ℝ) ≤ psi x := by
  have hp : 0 ≤ x := by linarith
  rw [← Real.rpow_mul hp, ← Real.rpow_mul hp]
  exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num :
    (5/6:ℝ)*(5/6)*(5/6) ≤ 3/5)).trans (psi_ge h)


def contraction (x : ℝ) := x^(5/6:ℝ)

theorem iterate_mono {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (j : ℕ) :
    contraction^[j] a ≤ contraction^[j] b := by
  induction j generalizing a b with
  | zero => exact ab
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (Real.rpow_nonneg ha _) (Real.rpow_le_rpow ha ab (by norm_num))

/-- Induction with a fixed initial tile and a variable remaining budget. -/
theorem finish (R : Rules P B K) {x : ℝ} (hx : 1 ≤ x) (j : ℕ) (s : Size)
    (le : s.x ≤ x) (stop : contraction^[j] s.x ≤ psi x) :
    P s (s.x+((K+1)*(B+1+j))*(1+psi x)) := by
  have hk : 0 ≤ K := by linarith [R.cost]
  have hb : 0 ≤ B := by linarith [R.cutoff]
  have hp := psi_nonneg (show 0 ≤ x by linarith)
  induction j generalizing s with
  | zero =>
    change s.x ≤ psi x at stop
    apply R.mono (R.direct s)
    push_cast
    have bigger : K ≤ (K+1)*(B+1+0) := by nlinarith
    exact add_le_add (le_refl _) (mul_le_mul bigger
      (by linarith [s.bx]) (by linarith [s.hb]) (by positivity))
  | succ j ih =>
    push_cast
    by_cases low : s.b ≤ B
    · apply R.mono (R.direct s)
      have basic : K*(1+s.b) ≤ K*(1+B) := by gcongr
      have lhs : K*(1+B) ≤ (K+1)*(B+1+(j+1:ℝ)) := by nlinarith
      have rhs := le_mul_of_one_le_right (show 0 ≤ (K+1)*(B+1+(j+1:ℝ)) by positivity)
        (show 1 ≤ 1+psi x by linarith)
      linarith
    obtain ⟨y,u,hy,ys,_,uy,lift⟩ := one_step R s (le_of_not_ge low)
    have yx := ys.trans le
    have ux := uy.trans ((power_drop hy).trans yx)
    have reach : contraction^[j] u.x ≤ psi x := by
      rw [Function.iterate_succ_apply] at stop
      apply le_trans _ stop
      exact iterate_mono (u.hb.trans u.bx) (uy.trans (Real.rpow_le_rpow
        (by linarith) ys (by norm_num))) j
    apply R.mono (lift _ (by positivity) (ih u ux reach))
    have pay := mul_le_mul_of_nonneg_left (psi_mono (show 0 ≤ y by linarith) yx)
      (show 0 ≤ K+1 by positivity)
    linarith

/-- The cost in companion Theorem 1 for an arbitrary varying triple of logs,
conditional on the elementary circuit operations and one local step. -/
theorem growing (R : Rules P B K) (s : Size) :
    P s (s.x+(3*(K+1)*(B+4))*(1+s.err)) := by
  have hk : 0 ≤ K := by linarith [R.cost]
  have hb : 0 ≤ B := by linarith [R.cutoff]
  have he := s.err_nonneg
  by_cases low : s.b ≤ B
  · apply R.mono (R.direct s)
    have basic : K*(1+s.b) ≤ K*(1+B) := by gcongr
    have bigger : K*(1+B) ≤ 3*(K+1)*(B+4) := by nlinarith
    have rhs := le_mul_of_one_le_right (show 0 ≤ 3*(K+1)*(B+4) by positivity)
      (show 1 ≤ 1+s.err by linarith)
    linarith
  obtain ⟨x,u,hx,_,pe,ux,lift⟩ := one_step R s (le_of_not_ge low)
  have reach : contraction^[2] u.x ≤ psi x := by
    change (u.x^(5/6:ℝ))^(5/6:ℝ) ≤ _
    have hu := u.hb.trans u.bx
    exact le_trans (Real.rpow_le_rpow (by positivity)
      (Real.rpow_le_rpow hu ux (by norm_num)) (by norm_num)) (three_powers hx)
  have hp := psi_nonneg (show 0 ≤ x by linarith)
  have outer := finish R hx 2 u (ux.trans (power_drop hx)) reach
  apply R.mono (lift _ (by positivity) outer)
  push_cast
  have pay := mul_le_mul_of_nonneg_left (show 1+psi x ≤ 3*(1+s.err) by linarith)
    (show 0 ≤ (K+1)*(B+4) by positivity)
  linarith

theorem square_example {k : ℝ} (hk : 1 ≤ k) :
    exponent k 1 1 = 1+k+1/(4*k) := by
  obtain ⟨_,_,eq,_⟩ := pad zero_lt_one hk zero_le_one (le_refl (1 : ℝ))
  obtain ⟨_,_,h⟩ := threshold_bounds (zero_lt_one.trans_le hk) zero_lt_one
  rw [eq, max_eq_left h.le, square_tail (zero_lt_one.trans_le hk) zero_lt_one]
  ring

end
end ThinMatmul.Aspect
