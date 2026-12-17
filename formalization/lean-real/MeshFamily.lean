import MeshRules
/-! The simultaneous circuit in each batch is compiled from the actual
path in its certificate. Its ambient allocation, the scale search and
the trial factor are charged separately from its arithmetic gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5300
noncomputable section
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale Shape
open MultiState (Leg)
variable {n d C B j : ℕ} {s : Size} {ad : Filtered C}
  {M : Meter C ad} {A E : ℝ}

namespace Batch
variable (b : Batch s C A n d ad) (w : Data C s.x n d) (ha : 3*(C:ℝ)+100000 ≤ A)

abbrev child (w : Data C s.x n d) :=
  s.scale _ (div_pos w.pos (show 0 < s.x by linarith [w.choice.two]))

theorem child_eq (w : Data C s.x n d) : (child (s:=s) w).x = outer C n d := by
  have pos : 0<s.x := by linarith [w.choice.two]
  rw [child,homogeneous]
  field_simp

include w ha in
theorem capacity : (fuel C n d:ℝ) ≤ 2^(s.x+(A+4)*d) := by
  apply (resources_bound n d C).trans (exp_mono ?_)
  linarith only [w.excess,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) d)]

def family (curve : Curved s) (w : Data C s.x n d) (ha : 3*(C:ℝ)+100000 ≤ A) :
    Family s (child (s:=s) w) ((A+4)*d) := by
  let t := child (s:=s) w
  have sx : 0 < s.x := by linarith [w.choice.two]
  have uy : t.x = outer C n d := child_eq w
  have hb := curve.pos.trans_le s.cb
  have high (i j : Leg) (ne : i ≠ j) :
      (b.u.width i:ℝ)*b.u.width j ≤ 2^(s.x-t.x+2*((A+4)*d)) := by
    apply (exp_mul (by positivity) (b.high i) (b.high j)).trans
    rw [uy]
    have z := mul_le_mul_of_nonneg_left (pair_le_one (hb.trans_le s.ba) hb curve.pos ne)
      (by positivity : (0:ℝ) ≤ 2*n*d)
    exact exp_mono (by linarith [w.excess,Nat.cast_nonneg (α:=ℝ) d])
  have low (i : Leg) :
      (2:ℝ)^(target s.a s.b s.c i-target t.a t.b t.c i-(A+4)*d) ≤ b.u.width i := by
    refine le_trans (exp_mono ?_) (b.low i)
    have v := mul_le_mul_of_nonneg_right w.lower
      (gain_pos (hb.trans_le s.ba) hb curve.pos i).le
    have eq : target s.a s.b s.c i = s.x * gain s.a s.b s.c i := by
      rw [curve.gain_eq]
      field_simp
    have eu : target t.a t.b t.c i = outer C n d * gain s.a s.b s.c i := by
      rw [curve.gain_eq]
      cases i <;> simp only [target,t,Size.scale] <;> ring
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨b.u.num,b.u.width .y,b.u.width .z,b.u.width .x,
    Engine.circuit b.u w.choice.big w.many,(Engine.circuit_spec b.u w.choice.big w.many).1,
    le_trans (exp_mono ?_) b.issued,low .y,low .z,low .x,high .y .z (by decide),
    high .z .x (by decide),high .y .x (by decide),
    le_trans (Nat.cast_le.mpr (Engine.circuit_spec b.u w.choice.big w.many).2) (capacity w ha)⟩
  have := child_eq (s:=s) w
  linarith [Nat.cast_nonneg (α:=ℝ) d]

include b in
theorem step (curve : Curved s) (w : Data C s.x n d) (ha : 3*(C:ℝ)+100000 ≤ A)
    (e : 0 ≤ E) (outer : Ready M (child (s:=s) w) ((child (s:=s) w).x+E) j) :
    Ready M s (s.x+E+(5*((A+4)*d)+10)) (j+2) := by
  let t := child (s:=s) w
  let F := b.family curve w ha
  let H := (A+4)*(d:ℝ)
  have h : 0≤H := mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by positivity)
  have grow : (83:ℝ)*d ≤ H := mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by positivity)
  have prop : t.x ≤ s.x := (child_eq w).trans_le
    (w.shrink.trans (power_drop (by linarith [w.choice.two])))
  obtain ⟨_,p,g,small,len⟩ := outer
  let R := p.batch (side_pos _) (side_pos _) (side_pos _) b.u b.accepted w.choice.big w.many
  have pre : (R.run.P.work:ℝ) ≤ 2^(s.x+E+2*H+3) := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (p.batch_work (side_pos _) (side_pos _)
      (side_pos _) b.u b.accepted w.choice.big w.many)).trans
    push_cast
    exact F.cost h e g.work
  have root : t.x+E+83*d ≤ s.x+E+2*H+3 := by linarith
  have fit : (fuel C n d:ℝ) ≤ 2^(s.x+E+2*H+3) :=
    (capacity w ha).trans (exp_mono (show s.x+H ≤ _ by linarith))
  have bound : Bound M R (s.x+E+2*H+3+2) :=
    g.batch (side_pos _) (side_pos _) (side_pos _) b.u b.accepted w.choice.big w.many root fit pre
  have origin : t.x+E ≤ s.x+E+2*H+3 := by linarith
  have cap : (↑(2^(n*d):ℕ):ℝ) ≤ 2^(s.x+E+2*H+3) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,Nat.cast_mul]
    refine exp_mono ?_
    have hi : 4*(d:ℝ) ≤ H := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    linarith only [w.pos,w.excess,hi,e,h,show 0≤(n:ℝ)*d by positivity]
  have included : Under (s.x+E+2*H+3) R.args :=
    Under.batch (side_pos _) (side_pos _) (side_pos _) b.u b.accepted w.choice.big w.many
      (g.work.trans (exp_mono origin)) (small.mono origin) fit cap
  have pd := Family.pos F.rows
  have pf := Family.pos F.cols
  have rx := Nat.mul_pos (side_pos t.a) pd
  have ry := Nat.mul_pos (side_pos t.b) (Family.pos F.inner)
  have rz := Nat.mul_pos (side_pos t.c) pf
  let Q := R.tile rx rz (below F.rows) (below F.inner) (below F.cols)
  have bill : (Q.run.P.work:ℝ) ≤ 2^(s.x+E+(5*H+7)) := by
    unfold Q
    erw [R.tile_work rx rz (below F.rows) (below F.inner) (below F.cols)]
    push_cast
    have rep := exp_mul (by positivity) (exp_mul (by positivity)
      (high_side h) (high_side h)) (high_side h)
    have unit := exp_add pre (F.output.trans (exp_mono
      (show s.x+2*H+2 ≤ s.x+E+2*H+3 by linarith)))
    exact (exp_mul (by positivity) rep unit).trans (exp_mono (by linarith))
  have ext : s.x+E+2*H+3+2 ≤ s.x+E+(5*H+7) := by linarith
  have final := bound.tile rx rz (below F.rows) (below F.inner) (below F.cols)
    (side_pos _) (side_pos _) (side_pos _) ext bill
  have high : s.x+E+(5*H+7)+1 ≤ s.x+E+(5*H+10) := by linarith
  refine ⟨by change _ ≤ s.x+E+(5*H+10);linarith [s.area],Q,final.mono high,?_,?_⟩
  · have top : s.x+E+(5*H+7) ≤ s.x+E+(5*H+10) := by linarith
    exact Under.tile (p:=R) rx ry rz (below F.rows) (below F.inner) (below F.cols)
      (side_pos _) (side_pos _) (side_pos _) (pre.trans (exp_mono (by linarith)))
      (included.mono (by linarith)) (bill.trans (exp_mono top))
  exact Nat.add_le_add_right len 2

end Batch
end ThinMatmul.Aspect.Mesh
