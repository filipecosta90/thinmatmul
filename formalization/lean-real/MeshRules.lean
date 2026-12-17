import MeshArgs
/-! Direct multiplication, tiling and orientation with a fixed upper
bound on the length of the resulting instruction sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {a b c d e f i j k n C B : ℕ} {s t : Size} {ad : Filtered C}
  {M : Meter C ad} {x y w K : ℝ}

def Ready (M : Meter C ad) (s : Size) (w : ℝ) (j : ℕ) :=
  s.a + s.b ≤ w ∧ ∃ p : Script C ad (side s.a) (side s.b) (side s.c),
    Bound M p w ∧ Under w p.args ∧ p.length ≤ j

theorem Ready.mono (h : Ready M s x j) (u : x ≤ y) (le : j ≤ k) : Ready M s y k := by
  obtain ⟨a,p,b,c,d⟩ := h
  exact ⟨a.trans u,p,b.mono u,c.mono u,d.trans le⟩

theorem Ready.direct (M : Meter C ad) (hk : 4 ≤ K) (s : Size) :
    Ready M s (s.x+K*(1+s.b)) 1 := by
  have h : 4*(1+s.b) ≤ K*(1+s.b) := mul_le_mul_of_nonneg_right hk (by linarith [s.hb])
  have pos : 0 ≤ s.x+K*(1+s.b) := by linarith [s.hb,s.bx]
  have b : Bound M (.direct (side s.a) (side s.b) (side s.c)) (s.x+K*(1+s.b)) := by
    apply Bound.direct (side_pos _) (side_pos _) (side_pos _) pos
    apply (mul_le_mul_of_nonneg_left (mul_le_mul s.pair (high_side s.hb)
      (by positivity) (by positivity)) (by norm_num : (0:ℝ)≤2)).trans
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    have twice (z : ℝ) : (2:ℝ)*2^z = 2^(1+z) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [twice]
    exact exp_mono (by linarith [s.hb,s.area])
  exact ⟨by linarith [s.hb,s.area],_,b,Under.dims (p:=.direct ..) (side_pos _) (side_pos _)
    (side_pos _) b.work,le_rfl⟩

theorem Ready.cover (hk : 5 ≤ K) (ha : t.a ≤ s.a) (hb : t.b = s.b)
    (hc : s.c ≤ t.c) (u : Ready M t w j) :
    Ready M s (w+(s.a-t.a)+K) (j+1) := by
  obtain ⟨e,p,g,small,len⟩ := u
  have rows : side s.a ≤ side (s.a-t.a)*side t.a := side_mul (by linarith)
  have inside : side s.b ≤ 1*side t.b := by rw [hb,one_mul]
  have outside : side s.c ≤ 1*side t.c := by rw [one_mul]; exact side_mono hc
  let P := p.tile (side_pos _) (side_pos _) rows inside outside
  have cost : (P.run.P.work:ℝ) ≤ 2^(w+(s.a-t.a)+4) := by
    unfold P
    rw [Script.tile_work]
    push_cast
    rw [mul_one,mul_one]
    have extra : (p.run.P.work:ℝ) + side t.a * side t.c ≤ 2^(w+3) := by
      have a := t.pair.trans (exp_mono (show t.a+t.b+2 ≤ w+2 by linarith))
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2)] at a ⊢
      norm_num at a ⊢
      linarith [g.work,show 0 ≤ (2:ℝ)^w by positivity]
    exact (exp_mul (by positivity) (high_side (sub_nonneg.mpr ha)) extra).trans
      (exp_mono (by linarith))
  have budget := g.tile (side_pos _) (side_pos _) rows inside outside
    (side_pos _) (side_pos _) (side_pos _) (by linarith : w ≤ w+(s.a-t.a)+4) cost
  have raise : w+(s.a-t.a)+4 ≤ w+(s.a-t.a)+K := by linarith
  refine ⟨by linarith,P,budget.mono (by linarith),?_,?_⟩
  · exact Under.tile (p:=p) (side_pos _) (side_pos _) (side_pos _) rows inside outside
      (side_pos _) (side_pos _) (side_pos _) (g.work.trans (exp_mono (by linarith)))
      (small.mono (by linarith)) (cost.trans (exp_mono raise))
  unfold P
  rw [Script.length];omega

theorem Ready.reorder {a b c : ℝ} (h : Ready M s w j)
    (p : [a,b,c].Perm [s.a,s.b,s.c]) :
    ∃ P : Script C ad (side a) (side b) (side c),
      Bound M P (w+4) ∧ Under (w+4) P.args ∧ P.length ≤ j+1 := by
  obtain ⟨e,Q,v,sizes,len⟩ := h
  have cost : ((Q.orient (p.map side)).run.P.work:ℝ) ≤ 2^(w+3) := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr (Q.orient_work (p.map side))).trans
    push_cast
    have t := s.pair.trans (exp_mono (show s.a+s.b+2 ≤ w+2 by linarith))
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)] at t ⊢
    norm_num at t ⊢
    linarith [v.work,show 0 ≤ (2:ℝ)^w by positivity]
  have hz := v.orient (p.map side) (side_pos _) (side_pos _) (side_pos _)
    (by linarith : w ≤ w+3) cost
  have enough : w ≤ w+4 := by linarith
  have dims := Under.dims (p:=Q.orient (p.map side)) (side_pos _) (side_pos _) (side_pos _) cost
  have original := Under.dims (p:=Q) (side_pos _) (side_pos _) (side_pos _) v.work
  refine ⟨Q.orient (p.map side),hz.mono (by linarith),?_,?_⟩
  · rw [Script.args]
    exact ((dims.mono (by linarith : w+3 ≤ w+4)).append
      (original.mono enough)).append (sizes.mono enough)
  rw [Script.length];omega

end ThinMatmul.Aspect.Mesh
