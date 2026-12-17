import ThinMatmul.GainsPair

/-!
Finite error bounds in an ordered field. A step t has midpoint
weight W = t/(1-t/2), so that an update v'=(1-t)v+tI satisfies
v'-v = W(I-(v+v')/2).
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {t x y r s : K}

def Within (r x : K) := -r ≤ x ∧ x ≤ r

theorem Within.mono (h : Within r x) (hle : r ≤ s) : Within s x := by
  unfold Within at *
  grind

theorem Within.nonneg (h : Within r x) : 0 ≤ r := by
  unfold Within at *
  grind

theorem Within.neg (h : Within r x) : Within r (-x) := by
  unfold Within at *
  grind

theorem Within.add (h : Within r x) (g : Within s y) : Within (r+s) (x+y) := by
  unfold Within at *
  grind

theorem Within.sub (h : Within r x) (g : Within s y) : Within (r+s) (x-y) := by
  rw [show x-y = x + -y by grind]
  exact h.add g.neg

theorem Within.scale (h : Within r x) (hs : 0 ≤ s) : Within (s*r) (s*x) := by
  have lo := mul_le_mul_of_nonneg_left h.1 hs
  have hi := mul_le_mul_of_nonneg_left h.2 hs
  rw [show s*(-r) = -(s*r) by grind] at lo
  exact ⟨lo,hi⟩

theorem Within.mul (h : Within r x) (g : Within s y) : Within (r*s) (x*y) := by
  have hs := g.nonneg
  by_cases e : 0 ≤ x
  · exact (g.scale e).mono (mul_le_mul_of_nonneg_right h.2 hs)
  · have m := (g.scale (show 0 ≤ -x by grind)).mono
      (mul_le_mul_of_nonneg_right h.neg.2 hs)
    rw [show x*y = -((-x)*y) by grind]
    exact m.neg

theorem Within.mid (h : Within r x) (g : Within r y) : Within r ((x+y)/2) := by
  unfold Within at *
  grind

theorem Within.update (h : Within r x) (g : Within r y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Within r (update t y x) := by
  have e := (h.scale (show 0 ≤ 1-t by grind)).add (g.scale ht)
  rw [show (1-t)*r+t*r = r by grind] at e
  exact e

theorem within_zero (hr : 0 ≤ r) : Within r 0 := by
  unfold Within
  grind

theorem within_one (h : 0 ≤ x) (h' : x ≤ 1) : Within 1 x := by
  unfold Within
  grind

theorem within_self (h : 0 ≤ x) : Within x x := by
  unfold Within
  grind

def W (t : K) := t/(1-t/2)
def mid (t i v : K) := (v+update t i v)/2

theorem W_spec (ht : 0 < t) (ht' : 2*t ≤ 1) :
    W t*(1-t/2) = t ∧ 0 < W t ∧ W t ≤ 2*t := by
  have hd : 0 < 1-t/2 := by grind
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1-t/2) by grind) (show 0 ≤ t by grind)
  have e : t ≤ 2*t*(1-t/2) := by rw [show 2*t*(1-t/2) = t*(2*(1-t/2)) by grind]; grind
  exact ⟨Field.div_mul_cancel (by grind), div_pos ht hd, div_le hd e⟩

theorem mid_update (ht : 0 < t) (ht' : 2*t ≤ 1) (i v : K) :
    update t i v - v = W t*(i-mid t i v) := by
  have e := (W_spec ht ht').1
  unfold mid update
  grind

theorem cubic_nonneg (ht : 0 ≤ t) : 0 ≤ t^3 := by
  rw [show t^3 = t*t^2 by grind]
  exact mul_nonneg ht sq_nonneg

end ThinMatmul.Gains
