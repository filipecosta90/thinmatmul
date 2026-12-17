import StraightAspect
import StraightIndependent

namespace ThinMatmul.Aspect
open Straight (Sim MM)
open ScanCost (cutoff)
noncomputable section

variable {s u : Size} {H E x y : ℝ} {i : ℕ}

theorem exp_mono {x y : ℝ} (le : x ≤ y) : (2:ℝ)^x ≤ 2^y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) le

theorem exp_mul {a b x y : ℝ} (ha : 0 ≤ a) (h : a ≤ 2^x) (k : b ≤ 2^y) :
    a*b ≤ 2^(x+y) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left k ha).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem exp_add {a b x : ℝ} (h : a ≤ 2^x) (k : b ≤ 2^x) :
    a+b ≤ 2^(x+1) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  linarith

theorem below (h : (2:ℝ)^(x-y-H) ≤ i) : side x ≤ side H*(side y*i) := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,Nat.cast_mul]
  have e : (2:ℝ)^x = 2^H*(2^y*2^(x-y-H)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [e]
  exact mul_le_mul (low_side _) (mul_le_mul (low_side _) h (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem batching {r : ℕ} (h : 0 < i) (e : 0≤E) (a : 0≤H) (supply : (2:ℝ)^(x-H) ≤ i)
    (need : (r:ℝ) ≤ 2^(x+E)) : (cutoff r i:ℝ) ≤ 2^(E+H+1) := by
  refine le_trans ?_ (high_side (add_nonneg e a))
  apply Nat.cast_le.mpr
  rw [ScanCost.cutoff_le_iff h]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply need.trans
  rw [show x+E = E+H+(x-H) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (low_side _) supply (by positivity) (by positivity)

/-- Each dot has enough digits to cover its target up to a factor 2^H.
Only the pair volumes are needed for the cost of the linear layers. -/
structure Family (s u : Size) (H : ℝ) where
  i : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  circuit : Sim i d e f
  valid : circuit.SimCorrect
  copies : (2:ℝ)^(u.x-H) ≤ i
  rows : (2:ℝ)^(s.a-u.a-H) ≤ d
  inner : (2:ℝ)^(s.b-u.b-H) ≤ e
  cols : (2:ℝ)^(s.c-u.c-H) ≤ f
  xy : (d:ℝ)*e ≤ 2^(s.x-u.x+2*H)
  yz : (e:ℝ)*f ≤ 2^(s.x-u.x+2*H)
  xz : (d:ℝ)*f ≤ 2^(s.x-u.x+2*H)
  work : (circuit.work:ℝ) ≤ 2^(s.x+H)

namespace Family
variable (F : Family s u H)

theorem volume :
    (F.d:ℝ)*F.e + F.e*F.f + F.d*F.f ≤ 2^(s.x-u.x+2*H+2) := by
  rw [show s.x-u.x+2*H+2 = s.x-u.x+2*H+1+1 by ring]
  exact exp_add (exp_add F.xy F.yz) (F.xz.trans (exp_mono (by linarith)))

theorem output : ((side u.a:ℝ)*F.d)*(side u.c*F.f) ≤ 2^(s.x+2*H+2) := by
  rw [mul_mul_mul_comm]
  exact (exp_mul (by positivity) u.pair F.xz).trans
    (exp_mono (by linarith [u.area]))

theorem pos (h : (2:ℝ)^x ≤ i) : 0 < i := by
  exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) h)

theorem cost {P : MM (side u.a) (side u.b) (side u.c)} (h : 0≤H) (e : 0≤E)
    (w : (P.work:ℝ) ≤ 2^(u.x+E)) :
    ((F.d:ℝ)*F.e + F.e*F.f + F.d*F.f)*P.work +
    (cutoff P.products F.i:ℝ)*F.circuit.work ≤ 2^(s.x+E+2*H+3) := by
  have le : (P.products:ℝ) ≤ 2^(u.x+E) := by
    apply le_trans _ w
    exact Nat.cast_le.mpr (by unfold Straight.Bilinear.work;omega)
  have ba := batching (pos F.copies) e h F.copies le
  rw [show s.x+E+2*H+3 = s.x+E+2*H+2+1 by ring]
  exact exp_add ((exp_mul (by positivity) F.volume w).trans (exp_mono (by linarith)))
    ((exp_mul (by positivity) ba F.work).trans (exp_mono (by linarith)))

include F in
theorem step (h : 0≤H) (e : 0≤E) (outer : Circuit u (u.x+E)) :
    Circuit s (s.x+E+(5*H+7)) := by
  obtain ⟨_,P,ok,w⟩ := outer
  have hp := Straight.positive P ok (side_pos _) (side_pos _) (side_pos _)
  have pd := pos F.rows
  have pf := pos F.cols
  obtain ⟨R,v,_,bound⟩ := Straight.Bilinear.independent ok F.valid hp (pos F.copies) pd pf
  have pre : (R.work:ℝ) ≤ 2^(s.x+E+2*H+3) := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr bound).trans
    push_cast
    exact F.cost h e w
  obtain ⟨Q,valid,_,le⟩ := Straight.Bilinear.tile v
    (Nat.mul_pos (side_pos _) pd) (Nat.mul_pos (side_pos _) pf)
    (below F.rows) (below F.inner) (below F.cols)
  refine ⟨by linarith [s.area],Q,valid,?_⟩
  apply (Nat.cast_le (α:=ℝ) |>.mpr le).trans
  push_cast
  have rep := exp_mul (by positivity) (exp_mul (by positivity)
    (high_side h) (high_side h)) (high_side h)
  have unit := exp_add pre (F.output.trans (exp_mono (by linarith)))
  exact (exp_mul (by positivity) rep unit).trans (exp_mono (by linarith))

end Family
end
end ThinMatmul.Aspect
