import StraightCurved

namespace ThinMatmul.Aspect
namespace Scale
open Real Filter Shape
open MultiState (Leg)
noncomputable section
variable {n d N : ℕ} {A K : ℝ} {s : Size}

theorem family (curve : Curved s) (w : Data K s.x n d) (F : Independent s K A n d) :
    ∃ u : Size, u.x = outer K n d ∧ Nonempty (Family s u ((A+4)*d)) := by
  have sx : 0<s.x := by linarith [w.choice.two]
  have pos := div_pos w.pos sx
  let u := s.scale _ pos
  have uy : u.x = outer K n d := by
    unfold u
    rw [homogeneous]
    field_simp
  have hb := curve.pos.trans_le s.cb
  have high (i j : Leg) (ne : i ≠ j) :
      (F.size i:ℝ)*F.size j ≤ 2^(s.x-u.x+2*((A+4)*d)) := by
    apply (exp_mul (by positivity) (F.high i) (F.high j)).trans
    rw [uy]
    have z := mul_le_mul_of_nonneg_left (pair_le_one (hb.trans_le s.ba) hb curve.pos ne)
      (by positivity : (0:ℝ) ≤ 2*n*d)
    exact exp_mono (by linarith [w.excess,Nat.cast_nonneg (α:=ℝ) d])
  have low (i : Leg) :
      (2:ℝ)^(target s.a s.b s.c i-target u.a u.b u.c i-(A+4)*d) ≤ F.size i := by
    refine le_trans (exp_mono ?_) (F.low i)
    have v := mul_le_mul_of_nonneg_right w.lower
      (gain_pos (hb.trans_le s.ba) hb curve.pos i).le
    have eq : target s.a s.b s.c i = s.x * gain s.a s.b s.c i := by
      rw [curve.gain_eq]
      field_simp
    have eu : target u.a u.b u.c i = outer K n d * gain s.a s.b s.c i := by
      rw [curve.gain_eq]
      cases i <;> simp only [target,u,Size.scale] <;> ring
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨u,uy,⟨F.copies,F.size .y,F.size .z,F.size .x,F.circuit,F.valid,
    le_trans (exp_mono ?_) F.count,low .y,low .z,low .x,high .y .z (by decide),
    high .z .x (by decide),high .y .x (by decide),F.cost.trans (exp_mono ?_)⟩⟩
  · linarith [Nat.cast_nonneg (α:=ℝ) d]
  linarith [w.excess]

def Supply (K A : ℝ) (N : ℕ) :=
  ∀ (s : Size), Curved s → ∀ n ≥ N, ∀ d, Data K s.x n d →
    (∀ i, 1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i) → Nonempty (Independent s K A n d)

theorem rules (hp : 0<K) (ha : 0≤A) (copies : Supply K A N) :
    ∃ B : ℝ, Rules Circuit B (40*(A+4)+7) := by
  obtain ⟨L,h⟩ := eventually_atTop.mp (data_eventually N hp)
  have price : 4 ≤ 40*(A+4)+7 := by linarith
  refine ⟨max L 2,le_max_right _ _,by linarith,fun q l => q.mono l,
    Circuit.direct price,?_,?_⟩
  · intro s t w hb ta tb tc q
    have large := (le_max_right _ _).trans hb
    exact Circuit.cover price s t (ta.trans_le (tile_bounds large s.ba).2) tb
      (le_trans (le_max_left ..) tc.ge) q
  intro s large pad broad
  have c : Curved s := ⟨(le_max_right ..).trans large,pad,broad⟩
  obtain ⟨n,hn,z⟩ := h s.x (((le_max_left ..).trans large).trans s.bx)
  obtain ⟨F⟩ := copies s c n hn _ z (c.gain_size z.choice)
  obtain ⟨u,y,⟨G⟩⟩ := family c z F
  refine ⟨u,y.trans_le z.shrink,?_⟩
  intro E he aux
  apply Circuit.mono (G.step (by positivity) he aux)
  have one : 1 ≤ psi s.x := le_trans
    (Real.one_le_rpow (by linarith [z.choice.two] : 1 ≤ s.x) (by norm_num))
    (psi_ge (by linarith [z.choice.two]))
  have d := mul_le_mul_of_nonneg_left z.upper (by linarith : 0 ≤ A+4)
  linarith

end
end Scale
end ThinMatmul.Aspect
